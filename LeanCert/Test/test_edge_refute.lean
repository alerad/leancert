module

public import LeanCert.Tactic.Refute
public import LeanCert.Tactic.IntervalAuto

@[expose] public section

open LeanCert.Core

/-- IntervalRat domain to exercise interval_refute on non-Set.Icc intervals. -/
def I01 : IntervalRat := ⟨0, 1, by norm_num⟩

theorem edge_refute_intervalrat : ∀ x ∈ I01, x * x ≤ (1 : ℚ) := by
  interval_refute
  certify_bound

theorem edge_refute_strict_intervalrat : ∀ x ∈ I01, x * x < (2 : ℚ) := by
  interval_refute
  certify_bound

/-- error: interval_refute: Expr.eval uses a different environment at index 0 -/
#guard_msgs in
example : ∀ x ∈ Set.Icc (1 : ℝ) 2, Expr.eval (fun _ => x - x) (.var 0) ≤ 0 := by
  interval_refute

/-- error: interval_refute: Expr.eval uses a different environment at index 1 -/
#guard_msgs in
example : ∀ x ∈ Set.Icc (1 : ℝ) 2, 0 < Expr.eval (fun _ => x) (.var 1) := by
  interval_refute

/--
error: ❌ Counter-example FOUND!
Input: x = (1)
Output: [1, 1]
Limit: 1
Violation: Lower bound 1 ≥ limit 1
The theorem is FALSE.
-/
#guard_msgs in
example : ∀ x ∈ Set.Icc (1 : ℝ) 1,
    Expr.eval (fun i => if i = 0 then x else 0) (.add (.var 0) (.var 1)) < 1 := by
  interval_refute
