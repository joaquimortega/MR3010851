/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.UniqueContinuation.Weights
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The reduced problem for unique continuation

The coefficients are globally smooth, the equation holds on a small ball, and there the matrix is
close to the identity. Here are the functions `μ`, `q`, `y` and the fields `U`, `T` of the
frequency function, and the pointwise bounds of `M`, `μ` and `U`.
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace Gradient

namespace CLS.UniqueContinuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation:max "ℝ^" ι:max => EuclideanSpace ℝ ι

/-- The hypotheses of the reduced problem: `M` is the matrix of the equation, `V` the potential and
`u` the solution. The equation holds on the ball of radius `r`, and `C` bounds everything there. -/
structure Reduced (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (V u : ℝ^ι → ℝ) (r C : ℝ) : Prop where
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The radius is at most `1`. -/
  r_le_one : r ≤ 1
  /-- The bound is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The ball is small compared with the bound. -/
  C_mul_r : C * r ≤ 1 / 2
  /-- The matrix is smooth. -/
  contDiff_M : ContDiff ℝ ∞ M
  /-- The potential is continuous. -/
  continuous_V : Continuous V
  /-- The solution is smooth. -/
  contDiff_u : ContDiff ℝ ∞ u
  /-- The matrix is symmetric. -/
  symm : ∀ x v w, ⟪M x v, w⟫ = ⟪v, M x w⟫
  /-- The matrix is the identity at `0`. -/
  M_zero : M 0 = 1
  /-- `div (M∇u) + V u = 0` on the ball. -/
  equation : ∀ x, ‖x‖ < r → vdiv (fun y ↦ M y (∇ u y)) x + V x * u x = 0
  /-- `M(x) = 1 + O(|x|)`. -/
  norm_sub_one : ∀ x, ‖x‖ < r → ‖M x - 1‖ ≤ C * ‖x‖
  /-- The derivative of `M` is bounded. -/
  norm_fderiv_M : ∀ x, ‖x‖ < r → ‖fderiv ℝ M x‖ ≤ C
  /-- The potential is bounded. -/
  abs_V : ∀ x, ‖x‖ < r → |V x| ≤ C
  /-- The solution is bounded. -/
  abs_u : ∀ x, ‖x‖ < r → |u x| ≤ C
  /-- The gradient is bounded. -/
  norm_grad : ∀ x, ‖x‖ < r → ‖∇ u x‖ ≤ C
  /-- The Hessian is bounded. -/
  norm_hess : ∀ x, ‖x‖ < r → ‖fderiv ℝ (∇ u) x‖ ≤ C

omit [DecidableEq ι] in
/-- The gradient of a smooth function is smooth. -/
lemma contDiff_gradient {u : ℝ^ι → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (∇ u) :=
  (InnerProductSpace.toDual ℝ ℝ^ι).symm.toContinuousLinearEquiv.contDiff.comp
    (hu.fderiv_right (m := ∞) (by simp))

/-- The function `μ = ⟨Mx, x⟩ / |x|²`. -/
noncomputable def muF (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (x : ℝ^ι) : ℝ :=
  if x = 0 then 1 else ⟪M x x, x⟫ / ‖x‖ ^ 2

/-- The field `U = Mx / μ`. -/
noncomputable def fieldU (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (x : ℝ^ι) : ℝ^ι := (muF M x)⁻¹ • M x x

/-- The function `q = ⟨M∇u, ∇u⟩`. -/
noncomputable def qF (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (x : ℝ^ι) : ℝ := ⟪M x (∇ u x), ∇ u x⟫

/-- The function `y = ⟨Mx, ∇u⟩`. -/
noncomputable def yF (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (x : ℝ^ι) : ℝ := ⟪M x x, ∇ u x⟫

/-- The field `T = qU - 2⟨U, ∇u⟩ M∇u`. -/
noncomputable def fieldT (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (x : ℝ^ι) : ℝ^ι :=
  qF M u x • fieldU M x - (2 * ⟪fieldU M x, ∇ u x⟫) • M x (∇ u x)

omit [DecidableEq ι] in
/-- `μ |x|² = ⟨Mx, x⟩`, also at `x = 0`. -/
lemma muF_mul_sq (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (x : ℝ^ι) : muF M x * ‖x‖ ^ 2 = ⟪M x x, x⟫ := by
  unfold muF
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 h))

namespace Reduced

variable {M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι} {V u : ℝ^ι → ℝ} {r C : ℝ} (h : Reduced M V u r C)
include h

/-- The matrix is differentiable. -/
lemma differentiable_M : Differentiable ℝ M := h.contDiff_M.differentiable (by simp)

/-- The solution is differentiable. -/
lemma differentiable_u : Differentiable ℝ u := h.contDiff_u.differentiable (by simp)

/-- The gradient of the solution is differentiable. -/
lemma differentiable_grad : Differentiable ℝ (∇ u) :=
  (contDiff_gradient h.contDiff_u).differentiable (by simp)

/-- The matrix is continuous. -/
private lemma continuous_M : Continuous M := h.contDiff_M.continuous

/-- The solution is continuous. -/
lemma continuous_u : Continuous u := h.contDiff_u.continuous

/-- The gradient of the solution is continuous. -/
private lemma continuous_grad : Continuous (∇ u) := (contDiff_gradient h.contDiff_u).continuous

/-- The function `μ` is measurable. -/
lemma measurable_muF : Measurable (muF M) := by
  have := h.continuous_M
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop))

/-- The field `U` is measurable. -/
private lemma measurable_fieldU : Measurable (fieldU M) := by
  have := h.continuous_M
  exact h.measurable_muF.inv.smul (Continuous.measurable (by fun_prop))

/-- The function `q` is continuous. -/
lemma continuous_qF : Continuous (qF M u) := by
  have := h.continuous_M
  have := h.continuous_grad
  unfold qF
  fun_prop

/-- The function `y` is continuous. -/
lemma continuous_yF : Continuous (yF M u) := by
  have := h.continuous_M
  have := h.continuous_grad
  unfold yF
  fun_prop

/-- The field `T` is measurable. -/
lemma measurable_fieldT : Measurable (fieldT M u) := by
  have h1 : Measurable fun x ↦ M x (∇ u x) := by
    have := h.continuous_M
    have := h.continuous_grad
    exact Continuous.measurable (by fun_prop)
  have h2 := h.continuous_qF.measurable.smul h.measurable_fieldU
  have h3 := (measurable_const (a := (2 : ℝ))).mul
    (Measurable.inner h.measurable_fieldU h.continuous_grad.measurable)
  exact h2.sub (h3.smul h1)

/-- On the ball, `C |x| ≤ 1/2`. -/
private lemma mul_norm_le_half {x : ℝ^ι} (hx : ‖x‖ < r) : C * ‖x‖ ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left hx.le h.C_nonneg).trans h.C_mul_r

/-- `|M(x)v - v| ≤ C |x| |v|`. -/
private lemma norm_sub_one_apply {x : ℝ^ι} (hx : ‖x‖ < r) (v : ℝ^ι) : ‖M x v - v‖ ≤ C * ‖x‖ * ‖v‖ :=
  (M x - 1).le_of_opNorm_le (h.norm_sub_one x hx) v

/-- `|M(x)v| ≤ (3/2) |v|` on the ball. -/
lemma norm_apply_le {x : ℝ^ι} (hx : ‖x‖ < r) (v : ℝ^ι) : ‖M x v‖ ≤ 3 / 2 * ‖v‖ := by
  have h1 := h.norm_sub_one_apply hx v
  have h2 := mul_le_mul_of_nonneg_right (h.mul_norm_le_half hx) (norm_nonneg v)
  have h3 := norm_le_norm_add_norm_sub' (M x v) v
  linarith

/-- `⟨M(x)v, v⟩ = |v|² + O(|x|) |v|²`. -/
private lemma abs_inner_sub_le {x : ℝ^ι} (hx : ‖x‖ < r) (v : ℝ^ι) :
    |⟪M x v, v⟫ - ‖v‖ ^ 2| ≤ C * ‖x‖ * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [real_inner_self_eq_norm_sq, pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.norm_sub_one_apply hx v) (norm_nonneg _)

/-- Ellipticity: `|v|²/2 ≤ ⟨M(x)v, v⟩ ≤ 2|v|²` on the ball. -/
lemma inner_bounds {x : ℝ^ι} (hx : ‖x‖ < r) (v : ℝ^ι) :
    ‖v‖ ^ 2 / 2 ≤ ⟪M x v, v⟫ ∧ ⟪M x v, v⟫ ≤ 2 * ‖v‖ ^ 2 := by
  have h1 := abs_le.1 (h.abs_inner_sub_le hx v)
  have h2 := mul_le_mul_of_nonneg_right (h.mul_norm_le_half hx) (sq_nonneg ‖v‖)
  constructor <;> nlinarith [h1.1, h1.2, sq_nonneg ‖v‖]

/-- `μ = 1 + O(|x|)`. -/
lemma abs_muF_sub_one {x : ℝ^ι} (hx : ‖x‖ < r) : |muF M x - 1| ≤ C * ‖x‖ := by
  by_cases h0 : x = 0
  · simp [muF, h0]
  have h1 : 0 < ‖x‖ ^ 2 := by positivity
  have h2 : muF M x - 1 = (⟪M x x, x⟫ - ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
    rw [muF, ite_eq_right h0]
    field_simp
  rw [h2, abs_div, abs_of_pos h1, div_le_iff₀ h1]
  exact h.abs_inner_sub_le hx x

/-- `1/2 ≤ μ ≤ 2` on the ball. -/
lemma muF_bounds {x : ℝ^ι} (hx : ‖x‖ < r) : 1 / 2 ≤ muF M x ∧ muF M x ≤ 2 := by
  have h1 := abs_le.1 ((h.abs_muF_sub_one hx).trans (h.mul_norm_le_half hx))
  constructor <;> linarith [h1.1, h1.2]

/-- `μ` is positive on the ball. -/
lemma muF_pos {x : ℝ^ι} (hx : ‖x‖ < r) : 0 < muF M x := by
  linarith [(h.muF_bounds hx).1]

/-- `1/μ ≤ 2` on the ball. -/
lemma inv_muF_le {x : ℝ^ι} (hx : ‖x‖ < r) : (muF M x)⁻¹ ≤ 2 := by
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (h.muF_bounds hx).1
  linarith

/-- `⟨x, U⟩ = |x|²`. -/
lemma inner_fieldU {x : ℝ^ι} (hx : ‖x‖ < r) : ⟪x, fieldU M x⟫ = ‖x‖ ^ 2 := by
  have := (h.muF_pos hx).ne'
  rw [fieldU, real_inner_smul_right, real_inner_comm, ← muF_mul_sq]
  field_simp

/-- `|U(x)| ≤ 3|x|` on the ball. -/
lemma norm_fieldU_le {x : ℝ^ι} (hx : ‖x‖ < r) : ‖fieldU M x‖ ≤ 3 * ‖x‖ := by
  have h0 := h.muF_pos hx
  rw [fieldU, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
  have := mul_le_mul (h.inv_muF_le hx) (h.norm_apply_le hx x) (norm_nonneg _) zero_le_two
  linarith

/-- The derivative of `U` at `0` is the identity. -/
private lemma hasFDerivAt_fieldU_zero : HasFDerivAt (fieldU M) (1 : ℝ^ι →L[ℝ] ℝ^ι) 0 := by
  have hO : (fun x ↦ fieldU M x - x) =O[𝓝 (0 : ℝ^ι)] fun x ↦ ‖x - 0‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (4 * C) ?_
    filter_upwards [ball_mem_nhds (0 : ℝ^ι) h.r_pos] with x hx
    rw [mem_ball_zero_iff] at hx
    have h0 := h.muF_pos hx
    have h1 : fieldU M x - x = (muF M x)⁻¹ • ((M x x - x) - (muF M x - 1) • x) := by
      have h2 : (M x x - x) - (muF M x - 1) • x = M x x - muF M x • x := by
        rw [sub_smul, one_smul]
        abel
      rw [h2, smul_sub, inv_smul_smul₀ h0.ne', fieldU]
    have h3 : ‖(M x x - x) - (muF M x - 1) • x‖ ≤ 2 * C * ‖x‖ ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h4 := h.norm_sub_one_apply hx x
      have h5 := mul_le_mul_of_nonneg_right (h.abs_muF_sub_one hx) (norm_nonneg x)
      nlinarith
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le), sub_zero, norm_pow, norm_norm]
    have := mul_le_mul (h.inv_muF_le hx) h3 (norm_nonneg _) zero_le_two
    linarith
  have h1 := (hO.hasFDerivAt one_lt_two).add (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ^ι))
  rw [zero_add] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  simp

/-- On the ball, `u² ≤ 2μu²`. -/
lemma sq_le_two_mul_muF {x : ℝ^ι} (hx : ‖x‖ < r) : u x ^ 2 ≤ 2 * (muF M x * u x ^ 2) := by
  have := mul_le_mul_of_nonneg_right (h.muF_bounds hx).1 (sq_nonneg (u x))
  linarith

/-- The derivative of the solution is bounded on the ball. -/
lemma norm_fderiv_u_le {x : ℝ^ι} (hx : ‖x‖ < r) : ‖fderiv ℝ u x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.C_nonneg fun v ↦ ?_
  rw [← inner_gradient_left]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_grad x hx) (norm_nonneg _))

/-- The second term in the derivative of the flux `Mw` is bounded by `C |w|`. -/
lemma norm_fderiv_M_flip_le {x : ℝ^ι} (hx : ‖x‖ < r) (w : ℝ^ι) :
    ‖(fderiv ℝ M x).flip w‖ ≤ C * ‖w‖ :=
  (fderiv ℝ M x).flip.le_of_opNorm_le
    ((ContinuousLinearMap.opNorm_flip _).trans_le (h.norm_fderiv_M x hx)) w

/-- The derivative of the field `Mx`. -/
lemma hasFDerivAt_Mx (x : ℝ^ι) :
    HasFDerivAt (fun y ↦ M y y) (M x + (fderiv ℝ M x).flip x) x := by
  have h1 := (h.differentiable_M x).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  simpa using h1

/-- For `x ≠ 0` in the ball, the derivative of `μ` is bounded by `5C`. -/
private lemma exists_hasFDerivAt_muF {x : ℝ^ι} (hx : ‖x‖ < r) (h0 : x ≠ 0) :
    ∃ Dmu : ℝ^ι →L[ℝ] ℝ, HasFDerivAt (muF M) Dmu x ∧ ‖Dmu‖ ≤ 5 * C := by
  have hn0 : 0 < ‖x‖ := norm_pos_iff.2 h0
  have hC := h.C_nonneg
  set DM := fderiv ℝ M x
  have hDMn : ‖DM‖ ≤ C := h.norm_fderiv_M x hx
  have hMx1 : HasFDerivAt (fun y ↦ M y y - y) (M x + DM.flip x - 1) x :=
    (h.hasFDerivAt_Mx x).sub (hasFDerivAt_id (𝕜 := ℝ) x)
  -- the derivative of `μ`
  set n : ℝ^ι → ℝ := fun y ↦ ⟪M y y - y, y⟫ with hn
  have hsq : HasFDerivAt (fun y : ℝ^ι ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnd := hMx1.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  have hinv := (hasDerivAt_inv (pow_ne_zero 2 hn0.ne')).comp_hasFDerivAt x hsq
  set Dn : ℝ^ι →L[ℝ] ℝ := fderiv ℝ n x with hDn
  have hnd' : HasFDerivAt n Dn x := hnd.differentiableAt.hasFDerivAt
  have hDnv : ∀ v, Dn v = ⟪M x x - x, v⟫ + ⟪(M x v - v) + DM v x, x⟫ := by
    intro v
    have e := hnd.fderiv
    simp only [id_eq] at e
    rw [hDn, hn, e]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, sub_apply,
      add_apply, ContinuousLinearMap.flip_apply,
      one_apply_eq_self]
    congr 2
    abel
  set Dmu : ℝ^ι →L[ℝ] ℝ := n x • (-((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)) + (‖x‖ ^ 2)⁻¹ • Dn
    with hDmu
  have hmud : HasFDerivAt (muF M) Dmu x := by
    have h1 := (hnd'.mul hinv).add_const 1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with y hy
    have : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
    rw [muF, ite_eq_right hy]
    simp only [hn, Pi.mul_apply, Function.comp_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hnx : |n x| ≤ C * ‖x‖ ^ 3 := by
    have := h.abs_inner_sub_le hx x
    rw [hn]
    simp only [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hDnb : ∀ v, |Dn v| ≤ 3 * C * ‖x‖ ^ 2 * ‖v‖ := by
    intro v
    rw [hDnv]
    have h1 : |⟪M x x - x, v⟫| ≤ C * ‖x‖ * ‖x‖ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h.norm_sub_one_apply hx x) (norm_nonneg _))
    have h2 : ‖DM v x‖ ≤ C * ‖v‖ * ‖x‖ := (DM v).le_of_opNorm_le (DM.le_of_opNorm_le hDMn v) x
    have h3 : |⟪(M x v - v) + DM v x, x⟫| ≤ (C * ‖x‖ * ‖v‖ + C * ‖v‖ * ‖x‖) * ‖x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add (h.norm_sub_one_apply hx v) h2)) (norm_nonneg _))
    refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans_eq ?_)
    ring
  have hDmub : ‖Dmu‖ ≤ 5 * C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h1 : Dmu v = (‖x‖ ^ 2)⁻¹ * Dn v - n x * ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, v⟫) := by
      simp [hDmu]
      ring
    rw [h1, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have h2 : |(‖x‖ ^ 2)⁻¹ * Dn v| ≤ 3 * C * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg ‖x‖)), inv_mul_le_iff₀ (by positivity)]
      exact (hDnb v).trans_eq (by ring)
    have h3 : |n x * ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, v⟫)| ≤ 2 * C * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (sq_nonneg (‖x‖ ^ 2))), abs_two]
      have h4 := abs_real_inner_le_norm x v
      calc |n x| * ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * |⟪x, v⟫|)
          ≤ (C * ‖x‖ ^ 3) * ((‖x‖ ^ 2) ^ 2)⁻¹ * (2 * (‖x‖ * ‖v‖)) := by gcongr
        _ = 2 * C * ‖v‖ := by field_simp
    linarith
  exact ⟨Dmu, hmud, hDmub⟩

/-- `U` is differentiable on the ball and `DU = 1 + O(|x|)`. -/
lemma exists_hasFDerivAt_fieldU {x : ℝ^ι} (hx : ‖x‖ < r) :
    ∃ L : ℝ^ι →L[ℝ] ℝ^ι, HasFDerivAt (fieldU M) L x ∧ ‖L - 1‖ ≤ 36 * C * ‖x‖ := by
  by_cases h0 : x = 0
  · subst h0
    exact ⟨1, h.hasFDerivAt_fieldU_zero, by simp⟩
  have hC := h.C_nonneg
  have hmu := h.muF_pos hx
  obtain ⟨Dmu, hmud, hDmub⟩ := h.exists_hasFDerivAt_muF hx h0
  set DM := fderiv ℝ M x
  have hMx : HasFDerivAt (fun y ↦ M y y) (M x + DM.flip x) x := h.hasFDerivAt_Mx x
  -- the derivative of `U`
  set Dinv : ℝ^ι →L[ℝ] ℝ := (-(muF M x ^ 2)⁻¹) • Dmu with hDinv
  have hid : HasFDerivAt (fun y ↦ (muF M y)⁻¹) Dinv x :=
    (hasDerivAt_inv hmu.ne').comp_hasFDerivAt x hmud
  refine ⟨_, hid.smul hMx, ?_⟩
  have hdec : (muF M x)⁻¹ • (M x + DM.flip x) + Dinv.smulRight (M x x) - 1
      = (muF M x)⁻¹ • (M x - 1) + ((muF M x)⁻¹ - 1) • (1 : ℝ^ι →L[ℝ] ℝ^ι)
        + (muF M x)⁻¹ • DM.flip x + Dinv.smulRight (M x x) := by
    module
  rw [hdec]
  have hi := h.inv_muF_le hx
  have hi0 : 0 ≤ (muF M x)⁻¹ := inv_nonneg.2 hmu.le
  have h1 : ‖(muF M x)⁻¹ • (M x - 1)‖ ≤ 2 * (C * ‖x‖) := by
    rw [norm_smul, Real.norm_of_nonneg hi0]
    exact mul_le_mul hi (h.norm_sub_one x hx) (norm_nonneg _) zero_le_two
  have h2 : ‖((muF M x)⁻¹ - 1) • (1 : ℝ^ι →L[ℝ] ℝ^ι)‖ ≤ 2 * (C * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h3 : (muF M x)⁻¹ - 1 = (muF M x)⁻¹ * (1 - muF M x) := by
      field_simp
    have h4 : |(muF M x)⁻¹ - 1| ≤ 2 * (C * ‖x‖) := by
      rw [h3, abs_mul, abs_of_nonneg hi0, abs_sub_comm]
      exact mul_le_mul hi (h.abs_muF_sub_one hx) (abs_nonneg _) zero_le_two
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans h4
  have h3 : ‖(muF M x)⁻¹ • DM.flip x‖ ≤ 2 * (C * ‖x‖) := by
    rw [norm_smul, Real.norm_of_nonneg hi0]
    exact mul_le_mul hi (h.norm_fderiv_M_flip_le hx x) (norm_nonneg _) zero_le_two
  have h4 : ‖Dinv.smulRight (M x x)‖ ≤ 30 * (C * ‖x‖) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hDinv, norm_smul, norm_neg, norm_inv, norm_pow,
      Real.norm_of_nonneg hmu.le, ← inv_pow]
    have h5 : (muF M x)⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hi0 hi 2
    have h6 := mul_le_mul (mul_le_mul h5 hDmub (norm_nonneg _) (by positivity))
      (h.norm_apply_le hx x) (norm_nonneg _) (by positivity)
    linarith
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 h2)) h3)) h4).trans_eq ?_
  ring

end Reduced

end CLS.UniqueContinuation
