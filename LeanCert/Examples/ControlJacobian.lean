/-
Copyright (c) 2026 LeanCert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanCert Contributors
-/
module

public import LeanCert.Tactic.IntervalAuto
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# A certified parameter interval for a continuous-time Jacobian

Interpret the state variables as position and velocity in a normalized linear oscillator.
The parameter enters the stiffness and damping through the same exponential coefficient.
-/

public section

namespace LeanCert.Examples.ControlJacobian

/-- A real matrix is Hurwitz if every point of its complex spectrum has negative real part. -/
def IsHurwitz (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.re < 0

/-- The eigenvalue equation for a real two-by-two matrix, expressed over the complex numbers. -/
theorem mem_spectrum_iff_quadratic (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (A.map Complex.ofReal) ↔
      z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    Algebra.algebraMap_eq_smul_one]
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map Complex.ofReal).det =
      z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.map_apply]
    ring
  rw [hdet]

/-- The sufficient two-dimensional continuous-time Routh–Hurwitz criterion. -/
theorem isHurwitz_of_trace_neg_of_det_pos (A : Matrix (Fin 2) (Fin 2) ℝ)
    (htrace : A.trace < 0) (hdet : 0 < A.det) : IsHurwitz A := by
  intro z hz
  have h := (mem_spectrum_iff_quadratic A z).mp hz
  have hre : z.re * z.re - z.im * z.im - A.trace * z.re + A.det = 0 := by
    simpa [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re] using congrArg Complex.re h
  have him : z.re * z.im + z.im * z.re - A.trace * z.im = 0 := by
    simpa [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im] using congrArg Complex.im h
  by_cases hz_im : z.im = 0
  · by_contra! hz_re
    have hmul : A.trace * z.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg htrace.le hz_re
    rw [hz_im] at hre
    nlinarith only [hre, hmul, mul_self_nonneg z.re, hdet]
  · have hfactor : (2 * z.re - A.trace) * z.im = 0 := by
      linear_combination him
    have hzero : 2 * z.re - A.trace = 0 := (mul_eq_zero.mp hfactor).resolve_right hz_im
    linarith only [hzero, htrace]

/-- Companion-form Jacobian with stiffness `3/2 - exp p` and damping `5/2 - exp p`. -/
noncomputable def jacobian (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; Real.exp p - 3 / 2, Real.exp p - 5 / 2]

private theorem jacobian_trace (p : ℝ) : (jacobian p).trace = Real.exp p - 5 / 2 := by
  simp [jacobian, Matrix.trace_fin_two_of]

private theorem jacobian_det (p : ℝ) : (jacobian p).det = 3 / 2 - Real.exp p := by
  simp [jacobian, Matrix.det_fin_two_of]

/-- Kernel-checked LeanCert enclosure on the entire rational parameter interval. -/
theorem exp_upper : ∀ p ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), Real.exp p ≤ 4 / 3 := by
  certify_bound (trust := kernel)

/-- Uniform margins for the trace and determinant. -/
theorem trace_det_margins {p : ℝ} (hp : p ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    (jacobian p).trace ≤ -(7 / 6 : ℝ) ∧ (1 / 6 : ℝ) ≤ (jacobian p).det := by
  rw [jacobian_trace, jacobian_det]
  have he := exp_upper p hp
  constructor <;> linarith only [he]

/-- Every Jacobian on the certified interval is Hurwitz. -/
theorem isHurwitz_jacobian {p : ℝ} (hp : p ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    IsHurwitz (jacobian p) := by
  obtain ⟨htr, hd⟩ := trace_det_margins hp
  exact isHurwitz_of_trace_neg_of_det_pos _ (lt_of_le_of_lt htr (by norm_num))
    (lt_of_lt_of_le (by norm_num) hd)

/-- At `log (3/2)` the stiffness vanishes and zero is an eigenvalue. -/
theorem zero_mem_spectrum_at_boundary :
    (0 : ℂ) ∈ spectrum ℂ ((jacobian (Real.log (3 / 2))).map Complex.ofReal) := by
  rw [mem_spectrum_iff_quadratic, jacobian_trace, jacobian_det, Real.exp_log (by norm_num)]
  norm_num

/-- Beyond the stability boundary, at `log 2`, the real number `1/2` is an eigenvalue. -/
theorem half_mem_spectrum_at_log_two :
    (1 / 2 : ℂ) ∈ spectrum ℂ ((jacobian (Real.log 2)).map Complex.ofReal) := by
  rw [mem_spectrum_iff_quadratic, jacobian_trace, jacobian_det, Real.exp_log (by norm_num)]
  norm_num

/-- An actual counterexample outside the certified interval. -/
theorem unstable_outside :
    (1 / 4 : ℝ) < Real.log 2 ∧ ¬ IsHurwitz (jacobian (Real.log 2)) := by
  constructor
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log (by norm_num)]
    exact lt_of_le_of_lt (exp_upper (1 / 4) ⟨by norm_num, le_rfl⟩) (by norm_num)
  · intro h
    have hhalf := h (1 / 2 : ℂ) half_mem_spectrum_at_log_two
    norm_num at hhalf

end LeanCert.Examples.ControlJacobian
