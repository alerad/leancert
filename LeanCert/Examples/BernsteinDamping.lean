/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
module

public import LeanCert.Validity.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Energy decay from a Bernstein damping certificate

For the scalar equation `u' = -u * damping u`, we certify a positive damping
margin on `[-2/3, 2/3]` and convert it to exponential decay of `u²` along any
trajectory that stays in the interval. At `u = 1`, the energy derivative is
positive.
-/

@[expose] public section

noncomputable section

namespace LeanCert.Examples.BernsteinDamping

open LeanCert.Core LeanCert.Validity.Bernstein

/-- State-dependent damping of the scalar vector field. -/
def damping (x : ℝ) : ℝ := 1 - x / 8 - 3 * x ^ 2 + 3 * x ^ 4 - x ^ 6

def vectorField (x : ℝ) : ℝ := -x * damping x

def energy (x : ℝ) : ℝ := x ^ 2

private def dampingExpr : Expr :=
  let x := Expr.var 0
  let x2 := Expr.mul x x
  let x4 := Expr.mul x2 x2
  let x6 := Expr.mul x4 x2
  .add (.add (.add (.add (.const 1) (.mul (.const (-1 / 8)) x))
    (.mul (.const (-3)) x2)) (.mul (.const 3) x4)) (.neg x6)

private theorem eval_dampingExpr (x : ℝ) :
    Expr.eval (fun _ => x) dampingExpr = damping x := by
  norm_num [dampingExpr, Expr.eval, damping]
  ring

/-- The kernel-checked Bernstein certificate gives a uniform positive margin. -/
theorem damping_margin (x : ℝ) (hx : x ∈ Set.Icc (-(2 / 3 : ℝ)) (2 / 3)) :
    1 / 16 ≤ damping x := by
  have h := verify_poly_lower_bound_Icc dampingExpr (-2 / 3) (2 / 3) (by norm_num)
    (1 / 16) 3 (by decide +kernel)
  have hx' : x ∈ Set.Icc ((-2 / 3 : ℚ) : ℝ) ((2 / 3 : ℚ) : ℝ) := by
    simpa [neg_div] using hx
  simpa [eval_dampingExpr] using h x hx'

private theorem hasDerivAt_energy {u : ℝ → ℝ} {r : ℝ}
    (h : HasDerivAt u (vectorField (u r)) r) :
    HasDerivAt (fun t => energy (u t)) (2 * u r * vectorField (u r)) r := by
  simpa [energy] using h.fun_pow 2

/-- The derivative of the energy in the direction of the vector field. -/
theorem energy_rate (x : ℝ) (hx : x ∈ Set.Icc (-(2 / 3 : ℝ)) (2 / 3)) :
    2 * x * vectorField x ≤ -(energy x / 8) := by
  have h := mul_le_mul_of_nonneg_left (damping_margin x hx) (sq_nonneg x)
  unfold vectorField energy
  nlinarith only [h]

/-- Energy decays along a solution that stays within the certified interval. -/
theorem energy_decay_on {u : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hsolve : ∀ r ∈ Set.Icc s t, HasDerivAt u (vectorField (u r)) r)
    (hstate : ∀ r ∈ Set.Icc s t, u r ∈ Set.Icc (-(2 / 3 : ℝ)) (2 / 3)) :
    energy (u t) ≤ Real.exp (-(t - s) / 8) * energy (u s) := by
  let weighted (r : ℝ) := Real.exp (r / 8) * energy (u r)
  let rate (r : ℝ) := Real.exp (r / 8) * (2 * u r * vectorField (u r) + energy (u r) / 8)
  have hderiv (r : ℝ) (hr : r ∈ Set.Icc s t) : HasDerivAt weighted (rate r) r := by
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (x / 8))
        (Real.exp (r / 8) * (1 / 8)) r := by
      simpa only [id_eq] using ((hasDerivAt_id r).div_const 8).exp
    convert hexp.mul (hasDerivAt_energy (hsolve r hr)) using 1
    dsimp only [rate]
    ring
  have hanti : AntitoneOn weighted (Set.Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hderiv r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (by linarith only [energy_rate (u r) (hstate r (interior_subset hr))]))
  have h := hanti (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  calc
    energy (u t) ≤ weighted s / Real.exp (t / 8) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [weighted, mul_comm] using h)
    _ = Real.exp (s / 8 - t / 8) * energy (u s) := by
      dsimp [weighted]
      rw [Real.exp_sub]
      ring
    _ = Real.exp (-(t - s) / 8) * energy (u s) := by
      congr 2
      ring

/-- Outside the certified interval, the energy derivative can be positive. -/
theorem energy_increases_at_one {u : ℝ → ℝ} {t : ℝ} (hstate : u t = 1)
    (hsolve : HasDerivAt u (vectorField (u t)) t) :
    HasDerivAt (fun r => energy (u r)) (1 / 4) t := by
  have h : 2 * (1 : ℝ) * vectorField 1 = 1 / 4 := by
    norm_num [vectorField, damping]
  simpa only [hstate, h] using hasDerivAt_energy hsolve

end LeanCert.Examples.BernsteinDamping
