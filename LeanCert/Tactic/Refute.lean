/-
Copyright (c) 2024 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
module

public import Lean
public import Mathlib.Tactic.Linter.UnusedTactic
public import LeanCert.Tactic.IntervalAuto
public import LeanCert.Engine.Search.CounterExample
public meta import Mathlib.Data.Finset.Sort
public meta import Mathlib.Tactic.Linter.UnusedTactic
public meta import LeanCert.Tactic.IntervalAuto
public meta import LeanCert.Engine.Search.CounterExample

/-!
# Counter-Example Hunting Tactic

This file provides a tactic for hunting counter-examples to bound claims.
Unlike `certify_bound` which proves bounds, `interval_refute` searches for
violations.

## Main tactics

* `interval_refute` - Search for counter-examples to the current goal

## Usage

```lean
-- A false theorem: x² ≤ 3 on [-2, 2]
example : ∀ x ∈ Set.Icc (-2 : ℝ) 2, x * x ≤ 3 := by
  interval_refute  -- ERROR: Counter-example found at x = 2, value = 4

-- A true theorem (no counter-example found)
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x * x ≤ 1 := by
  interval_refute  -- INFO: No counter-example found, theorem appears true!
  certify_bound   -- Actually proves it
```

## How it works

`interval_refute` uses global optimization to search for violations:
- For `f(x) ≤ c`: maximizes `f(x)`, checks if max > c
- For `c ≤ f(x)`: minimizes `f(x)`, checks if min < c

A returned counter-example is a concrete rational point whose checked singleton
enclosure lies wholly in the violating region.

For an explicit `Expr.eval ρ e`, the search checks the environment at every index
used by `e`. Index `0` must denote the bound variable and other indices must be zero.
-/

public noncomputable meta section

open Lean Meta Elab Tactic Term
open LeanCert.Tactic.Auto
open LeanCert.Engine.Optimization
open LeanCert.Engine.Search
open LeanCert.Core (IntervalRat)

namespace LeanCert.Tactic

-- Use qualified names to avoid ambiguity with Lean.Expr
abbrev LBExpr := LeanCert.Core.Expr

/-! ## Configuration -/

/-- Configuration for the refute tactic -/
structure RefuteConfig where
  /-- Maximum iterations for optimization -/
  maxIterations : Nat := 2000
  /-- Taylor depth for evaluation -/
  taylorDepth : Nat := 20
  /-- Tolerance for optimization -/
  tolerance : ℚ := 1/10000
  deriving Repr

instance : Inhabited RefuteConfig := ⟨{}⟩

/-! ## Helper functions -/

/-- Extract interval info (lo, hi) from IntervalInfo -/
private def extractIntervalBounds (info : IntervalInfo) : TacticM (ℚ × ℚ) := do
  match info.fromSetIcc with
  | some (lo, hi, _, _, _, _, _) => return (lo, hi)
  | none =>
    try
      let intervalVal ← unsafe evalExpr IntervalRat (mkConst ``IntervalRat) info.intervalRat
      return (intervalVal.lo, intervalVal.hi)
    catch _ =>
      throwError "interval_refute: Only literal Set.Icc or IntervalRat intervals are supported"

/-- Build a Box from interval bounds -/
private def mkBox (lo hi : ℚ) : Box :=
  if hle : lo ≤ hi then
    ({ lo := lo, hi := hi, le := hle } : IntervalRat) :: []
  else
    -- Fallback (should not happen for valid intervals)
    ({ lo := 0, hi := 1, le := by norm_num } : IntervalRat) :: []

/-- Reify a function expression to AST -/
private def reifyFunc (func : Lean.Expr) : TacticM LBExpr := do
  lambdaTelescope func fun vars body => do
    if body.getAppFn.isConstOf ``LeanCert.Core.Expr.eval then
      let #[env, astExpr] := body.getAppArgs
        | throwError "interval_refute: Unexpected Expr.eval structure"
      let #[x] := vars
        | throwError "interval_refute: Expected one bound variable"
      let astVal ← unsafe evalExpr LBExpr (mkConst ``LeanCert.Core.Expr) astExpr
      -- A singleton search box assigns the bound variable at index 0 and zero elsewhere.
      for index in astVal.freeVars.sort do
        let expected ← if index == 0 then pure x else mkNumeral (← inferType x) 0
        let actual ← instantiateMVars (mkApp env (mkNatLit index))
        if actual.hasExprMVar || !(← isDefEq actual expected) then
          throwError "interval_refute: Expr.eval uses a different environment at index {index}"
      return astVal
    else
      let astExpr := (← LeanCert.Meta.reifyWithReport func).expr
      unsafe evalExpr LBExpr (mkConst ``LeanCert.Core.Expr) astExpr

/-! ## Main tactic implementation -/

/-- The core refutation logic -/
private def refuteCore (cfg : RefuteConfig) : TacticM Unit := do
  let goal ← getMainGoal
  let goalType ← goal.getType

  -- Parse the goal
  let some boundGoal ← parseBoundGoal goalType
    | throwError "interval_refute: Goal is not a bound.\n\
                  Expected: ∀ x ∈ I, f(x) ≤ c or ∀ x ∈ I, c ≤ f(x)"

  match boundGoal with
  | .forallLe _name interval func bound =>
    -- Goal: ∀ x ∈ I, f(x) ≤ c
    -- To refute: find x where f(x) > c
    refuteUpperBound interval func bound cfg

  | .forallGe _name interval func bound =>
    -- Goal: ∀ x ∈ I, c ≤ f(x)
    -- To refute: find x where f(x) < c
    refuteLowerBound interval func bound cfg

  | .forallLt _name interval func bound =>
    -- Goal: ∀ x ∈ I, f(x) < c
    -- To refute: find x where f(x) ≥ c
    refuteStrictUpperBound interval func bound cfg

  | .forallGt _name interval func bound =>
    -- Goal: ∀ x ∈ I, c < f(x)
    -- To refute: find x where f(x) ≤ c
    refuteStrictLowerBound interval func bound cfg

where
  /-- Refute ∀ x ∈ I, f(x) ≤ c -/
  refuteUpperBound (interval : IntervalInfo) (func bound : Lean.Expr)
      (cfg : RefuteConfig) : TacticM Unit := do
    -- Extract bounds
    let (lo, hi) ← extractIntervalBounds interval
    let box := mkBox lo hi

    -- Extract the limit value
    let limitOpt ← extractRatFromReal bound
    let some limit := limitOpt
      | throwError "interval_refute: Cannot extract rational from bound: {bound}"

    -- Reify the function
    let ast ← reifyFunc func

    -- Build optimization config
    let optCfg : GlobalOptConfig := {
      maxIterations := cfg.maxIterations
      taylorDepth := cfg.taylorDepth
      tolerance := cfg.tolerance
    }

    -- Search for violation
    let result ← match findViolation ast box limit optCfg with
      | .ok result => pure result
      | .error err => throwError "interval_refute: checked evaluation failed: {repr err}"

    match result with
    | none =>
      logInfo m!"No concrete counter-example was certified for f(x) ≤ {limit} on [{lo}, {hi}].\n\
                 This search result is inconclusive; use certify_bound to prove the claim."

    | some ce =>
      let pointStr := ce.point.map toString |>.intersperse ", " |> String.join
      throwError m!"❌ Counter-example FOUND!\n\
                    Input: x = ({pointStr})\n\
                    Output: [{ce.valueLo}, {ce.valueHi}]\n\
                    Limit: {limit}\n\
                    Violation: Lower bound {ce.valueLo} > limit {limit}\n\
                    The theorem is FALSE.\n\
                    Iterations: {ce.iterations}"

  /-- Refute ∀ x ∈ I, c ≤ f(x) -/
  refuteLowerBound (interval : IntervalInfo) (func bound : Lean.Expr)
      (cfg : RefuteConfig) : TacticM Unit := do
    let (lo, hi) ← extractIntervalBounds interval
    let box := mkBox lo hi

    let limitOpt ← extractRatFromReal bound
    let some limit := limitOpt
      | throwError "interval_refute: Cannot extract rational from bound: {bound}"

    let ast ← reifyFunc func

    let optCfg : GlobalOptConfig := {
      maxIterations := cfg.maxIterations
      taylorDepth := cfg.taylorDepth
      tolerance := cfg.tolerance
    }

    let result ← match findViolationLower ast box limit optCfg with
      | .ok result => pure result
      | .error err => throwError "interval_refute: checked evaluation failed: {repr err}"

    match result with
    | none =>
      logInfo m!"No concrete counter-example was certified for {limit} ≤ f(x) on [{lo}, {hi}].\n\
                 This search result is inconclusive; use certify_bound to prove the claim."

    | some ce =>
      let pointStr := ce.point.map toString |>.intersperse ", " |> String.join
      throwError m!"❌ Counter-example FOUND!\n\
                    Input: x = ({pointStr})\n\
                    Output: [{ce.valueLo}, {ce.valueHi}]\n\
                    Limit: {limit}\n\
                    Violation: Upper bound {ce.valueHi} < limit {limit}\n\
                    The theorem is FALSE.\n\
                    Iterations: {ce.iterations}"

  /-- Refute ∀ x ∈ I, f(x) < c -/
  refuteStrictUpperBound (interval : IntervalInfo) (func bound : Lean.Expr)
      (cfg : RefuteConfig) : TacticM Unit := do
    let (lo, hi) ← extractIntervalBounds interval
    let box := mkBox lo hi

    let limitOpt ← extractRatFromReal bound
    let some limit := limitOpt
      | throwError "interval_refute: Cannot extract rational from bound: {bound}"

    let ast ← reifyFunc func

    let optCfg : GlobalOptConfig := {
      maxIterations := cfg.maxIterations
      taylorDepth := cfg.taylorDepth
      tolerance := cfg.tolerance
    }

    let result ← match findViolationStrict ast box limit optCfg with
      | .ok result => pure result
      | .error err => throwError "interval_refute: checked evaluation failed: {repr err}"

    match result with
    | none =>
      logInfo m!"No concrete counter-example was certified for f(x) < {limit} on [{lo}, {hi}].\n\
                 This search result is inconclusive."

    | some ce =>
      let pointStr := ce.point.map toString |>.intersperse ", " |> String.join
      throwError m!"❌ Counter-example FOUND!\n\
                    Input: x = ({pointStr})\n\
                    Output: [{ce.valueLo}, {ce.valueHi}]\n\
                    Limit: {limit}\n\
                    Violation: Lower bound {ce.valueLo} ≥ limit {limit}\n\
                    The theorem is FALSE."

  /-- Refute ∀ x ∈ I, c < f(x) -/
  refuteStrictLowerBound (interval : IntervalInfo) (func bound : Lean.Expr)
      (cfg : RefuteConfig) : TacticM Unit := do
    let (lo, hi) ← extractIntervalBounds interval
    let box := mkBox lo hi

    let limitOpt ← extractRatFromReal bound
    let some limit := limitOpt
      | throwError "interval_refute: Cannot extract rational from bound: {bound}"

    let ast ← reifyFunc func

    let optCfg : GlobalOptConfig := {
      maxIterations := cfg.maxIterations
      taylorDepth := cfg.taylorDepth
      tolerance := cfg.tolerance
    }

    let result ← match findViolationStrictLower ast box limit optCfg with
      | .ok result => pure result
      | .error err => throwError "interval_refute: checked evaluation failed: {repr err}"

    match result with
    | none =>
      logInfo m!"No concrete counter-example was certified for {limit} < f(x) on [{lo}, {hi}].\n\
                 This search result is inconclusive."

    | some ce =>
      let pointStr := ce.point.map toString |>.intersperse ", " |> String.join
      throwError m!"❌ Counter-example FOUND!\n\
                    Input: x = ({pointStr})\n\
                    Output: [{ce.valueLo}, {ce.valueHi}]\n\
                    Limit: {limit}\n\
                    Violation: Upper bound {ce.valueHi} ≤ limit {limit}\n\
                    The theorem is FALSE."

/-! ## Syntax and tactic -/

/-- Syntax for the refute tactic -/
syntax (name := intervalRefute) "interval_refute" (num)? : tactic

-- Counter-example search is diagnostic and intentionally leaves the goal unchanged.
allow_unused_tactic intervalRefute

@[tactic intervalRefute]
def evalIntervalRefute : Tactic := fun stx => do
  -- Parse optional depth argument
  let depth : Nat := match stx[1].getOptional? with
    | some numStx =>
      match numStx.isNatLit? with
      | some n => n
      | none => 20
    | none => 20

  let cfg : RefuteConfig := {
    maxIterations := 2000
    taylorDepth := depth
    tolerance := 1/10000
  }
  refuteCore cfg

end LeanCert.Tactic
