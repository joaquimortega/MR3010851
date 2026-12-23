/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The weights `(s - |x|²)_+^k`

Their derivatives in `x` and in `s`, the derivative of `∫ f(x) (s - |x|²)_+^k dx` with respect to
`s`, and the integral of the divergence of a vector field.
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace CLS.UniqueContinuation

/-- The derivative of `t ↦ (max t 0)^k` for `k ≥ 2`. -/
private lemma hasDerivAt_max_zero_pow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ k) (k * max t 0 ^ (k - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : (fun t : ℝ ↦ max t 0 ^ k) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs), zero_pow (by omega)]
    rw [max_eq_right ht.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h
  · have h : (fun t : ℝ ↦ max t 0 ^ k) =O[𝓝 (0 : ℝ)] fun t ↦ ‖t - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      have h1 : |max t 0| ≤ |t| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
      simp only [sub_zero, norm_pow, Real.norm_eq_abs, abs_abs, one_mul]
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 k).trans
        (pow_le_pow_of_le_one (abs_nonneg _) ht.le hk)
    have h2 := (h.hasFDerivAt one_lt_two).hasDerivAt
    simpa [zero_pow (show k - 1 ≠ 0 by omega)] using h2
  · have h : (fun t : ℝ ↦ max t 0 ^ k) =ᶠ[𝓝 t] fun s ↦ s ^ k := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_left (le_of_lt hs)]
    rw [max_eq_left ht.le]
    exact (hasDerivAt_pow k t).congr_of_eventuallyEq h

variable {ι : Type*} [Fintype ι]

/-- The weight `(s - |x|²)_+^k`. -/
noncomputable def wt (s : ℝ) (k : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := max (s - ‖x‖ ^ 2) 0 ^ k

/-- The weight is nonnegative. -/
lemma wt_nonneg (s : ℝ) (k : ℕ) (x : EuclideanSpace ℝ ι) : 0 ≤ wt s k x :=
  pow_nonneg (le_max_right _ _) _

/-- The weight is continuous in `x`. -/
@[fun_prop]
lemma continuous_wt (s : ℝ) (k : ℕ) : Continuous (wt (ι := ι) s k) := by
  unfold wt
  fun_prop

/-- The weight vanishes outside the ball of radius `√s`. -/
lemma wt_eq_zero {s : ℝ} {k : ℕ} (hk : k ≠ 0) {x : EuclideanSpace ℝ ι} (hx : s ≤ ‖x‖ ^ 2) :
    wt s k x = 0 := by
  rw [wt, max_eq_right (by linarith), zero_pow hk]

/-- Inside the ball of radius `√s` the weight is `(s - |x|²)^k`. -/
lemma wt_of_le {s : ℝ} (k : ℕ) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ^ 2 ≤ s) :
    wt s k x = (s - ‖x‖ ^ 2) ^ k := by
  rw [wt, max_eq_left (by linarith)]

/-- The weight vanishes exactly outside the open ball of radius `√s`. -/
lemma wt_eq_zero_iff {s : ℝ} {k : ℕ} (hk : k ≠ 0) {x : EuclideanSpace ℝ ι} :
    wt s k x = 0 ↔ s ≤ ‖x‖ ^ 2 := by
  rw [wt, pow_eq_zero_iff hk, max_eq_right_iff, sub_nonpos]

/-- The support of the weight lies in the ball of radius `√s`. -/
lemma norm_le_sqrt_of_wt_ne_zero {s : ℝ} {k : ℕ} (hk : k ≠ 0) {x : EuclideanSpace ℝ ι}
    (hx : wt s k x ≠ 0) : ‖x‖ ≤ √s :=
  Real.le_sqrt_of_sq_le (not_le.1 fun h ↦ hx ((wt_eq_zero_iff hk).2 h)).le

/-- If `s ≤ r²`, the support of the weight lies in the ball of radius `r`. -/
lemma norm_lt_of_wt_ne_zero {s r : ℝ} {k : ℕ} (hk : k ≠ 0) (hr : 0 ≤ r) (hs : s ≤ r ^ 2)
    {x : EuclideanSpace ℝ ι} (hx : wt s k x ≠ 0) : ‖x‖ < r := by
  by_contra! h
  exact hx (wt_eq_zero hk (hs.trans (pow_le_pow_left₀ hr h 2)))

/-- The weight is at most `S^k` if `s ≤ S`. -/
lemma wt_le {s S : ℝ} (hs : s ≤ S) (hS : 0 ≤ S) (k : ℕ) (x : EuclideanSpace ℝ ι) :
    wt s k x ≤ S ^ k := by
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ hS) _
  nlinarith [sq_nonneg ‖x‖]

/-- The weight of order `k + 1` is the weight of order `k` times `(s - |x|²)_+`. -/
lemma wt_succ (s : ℝ) (k : ℕ) (x : EuclideanSpace ℝ ι) :
    wt s (k + 1) x = wt s k x * max (s - ‖x‖ ^ 2) 0 := pow_succ _ _

/-- `s w^k = w^{k+1} + |x|² w^k`. -/
lemma mul_wt {s : ℝ} {k : ℕ} (hk : k ≠ 0) (x : EuclideanSpace ℝ ι) :
    s * wt s k x = wt s (k + 1) x + ‖x‖ ^ 2 * wt s k x := by
  rcases le_total s (‖x‖ ^ 2) with h | h
  · rw [wt_eq_zero hk h, wt_eq_zero k.succ_ne_zero h]
    ring
  · rw [wt_of_le _ h, wt_of_le _ h]
    ring

/-- The gradient in `x` of `(s - |x|²)_+^k` is `-2k (s - |x|²)_+^(k-1) x`. -/
private lemma hasFDerivAt_wt (s : ℝ) {k : ℕ} (hk : 2 ≤ k) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (wt s k) ((-(2 * k) * wt s (k - 1) x) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ s - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub s
  refine ((hasDerivAt_max_zero_pow hk _).comp_hasFDerivAt x h1).congr_fderiv ?_
  ext v
  simp [wt]
  ring

/-- A locally bounded function times a weight is integrable. -/
lemma integrable_mul_wt {f : EuclideanSpace ℝ ι → ℝ} (hf : AEStronglyMeasurable f volume)
    {r B s : ℝ} (hr : 0 ≤ r) (hs : s < r ^ 2) (hb : ∀ x, ‖x‖ < r → |f x| ≤ B)
    {k : ℕ} (hk : k ≠ 0) : Integrable fun x ↦ f x * wt s k x := by
  have hi : Integrable ((closedBall (0 : EuclideanSpace ℝ ι) r).indicator
      fun _ ↦ |B| * (r ^ 2) ^ k) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine hi.mono' (hf.mul (continuous_wt s k).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  by_cases h : wt s k x = 0
  · rw [h, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _
  have hx := norm_lt_of_wt_ne_zero hk hr hs.le h
  rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx.le), norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (wt_nonneg _ _ _)]
  exact mul_le_mul ((hb x hx).trans (le_abs_self _)) (wt_le hs.le (sq_nonneg _) _ _)
    (wt_nonneg _ _ _) (abs_nonneg _)

/-- Differentiation of `∫ f (s - |x|²)_+^k` with respect to `s`. -/
lemma hasDerivAt_integral_mul_wt {f : EuclideanSpace ℝ ι → ℝ}
    (hf : AEStronglyMeasurable f volume) {r B s : ℝ} (hr : 0 ≤ r) (hs : s < r ^ 2)
    (hb : ∀ x, ‖x‖ < r → |f x| ≤ B) {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (fun s ↦ ∫ x, f x * wt s k x) (k * ∫ x, f x * wt s (k - 1) x) s := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  have hi : Integrable ((closedBall (0 : EuclideanSpace ℝ ι) r).indicator
      fun _ ↦ |B| * (k * (r ^ 2) ^ (k - 1))) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hd : ∀ (x : EuclideanSpace ℝ ι) (t : ℝ),
      HasDerivAt (fun t ↦ f x * wt t k x) (f x * (k * wt t (k - 1) x)) t := by
    intro x t
    refine HasDerivAt.const_mul _ ?_
    exact (hasDerivAt_max_zero_pow hk _).comp_sub_const t (‖x‖ ^ 2)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x ↦ f x * wt t k x) (F' := fun t x ↦ f x * (k * wt t (k - 1) x))
    (bound := (closedBall (0 : EuclideanSpace ℝ ι) r).indicator
      fun _ ↦ |B| * (k * (r ^ 2) ^ (k - 1))) (Iio_mem_nhds hs)
    (Eventually.of_forall fun t ↦ hf.mul (continuous_wt t k).aestronglyMeasurable)
    (integrable_mul_wt hf hr hs hb hk0)
    (hf.mul (by fun_prop)) (ae_of_all _ fun x t ht ↦ ?_) hi
    (ae_of_all _ fun x t _ ↦ hd x t)).2
  · refine this.congr_deriv ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  by_cases h : wt t (k - 1) x = 0
  · rw [h, mul_zero, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _
  have hx := norm_lt_of_wt_ne_zero hk1 hr (le_of_lt ht) h
  rw [indicator_of_mem (mem_closedBall_zero_iff.2 hx.le), norm_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (wt_nonneg _ _ _), Real.norm_natCast]
  refine mul_le_mul ((hb x hx).trans (le_abs_self _)) ?_
    (mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _ _)) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (wt_le (le_of_lt ht) (sq_nonneg _) _ _) (Nat.cast_nonneg _)

/-- The integral of the derivative of a compactly supported function with bounded derivative is
zero. -/
private lemma integral_fderiv_apply_eq_zero {φ : EuclideanSpace ℝ ι → ℝ} (hd : Differentiable ℝ φ)
    (hc : HasCompactSupport φ) {B : ℝ} (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ B)
    (v : EuclideanSpace ℝ ι) : ∫ x, fderiv ℝ φ x v = 0 := by
  have h1 : Integrable φ := hd.continuous.integrable_of_hasCompactSupport hc
  have h2 : Integrable fun x ↦ fderiv ℝ φ x v := by
    have hc' : HasCompactSupport fun x ↦ fderiv ℝ φ x v := hc.fderiv_apply ℝ v
    refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 ?_
    refine IntegrableOn.of_bound hc'.measure_lt_top
      (measurable_fderiv_apply_const ℝ φ v).aestronglyMeasurable (B * ‖v‖)
      (ae_of_all _ fun x ↦ ?_)
    exact (fderiv ℝ φ x).le_of_opNorm_le (hb x) v
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) (g := φ) (by simp) (by simpa using h2)
    (by simpa using h1) (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hd x)
  simpa using h3

/-- The divergence `∑ ∂_i F_i` of a vector field. -/
noncomputable def vdiv [DecidableEq ι] (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) i

variable [DecidableEq ι]

/-- The integral of the divergence of a compactly supported field with bounded derivative is
zero. -/
private lemma integral_vdiv_eq_zero {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hd : Differentiable ℝ F) (hc : HasCompactSupport F) {B : ℝ} (hb : ∀ x, ‖fderiv ℝ F x‖ ≤ B) :
    ∫ x, vdiv F x = 0 := by
  have key : ∀ i : ι, (∀ x, fderiv ℝ F x (EuclideanSpace.single i 1) i
        = fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)) ∧
      Integrable (fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1) i) ∧
      ∫ x, fderiv ℝ F x (EuclideanSpace.single i 1) i = 0 := by
    intro i
    set p : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hφ : ∀ x, fderiv ℝ (fun y ↦ F y i) x = p.comp (fderiv ℝ F x) := fun x ↦
      (p.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
    have h1 : ∀ x, fderiv ℝ F x (EuclideanSpace.single i 1) i
        = fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := fun x ↦ by
      rw [hφ]
      rfl
    have h2 : HasCompactSupport fun y ↦ F y i := hc.comp_left (g := p) (map_zero p)
    have h3 : Differentiable ℝ fun y ↦ F y i := p.differentiable.comp hd
    have h4 : ∀ x, ‖fderiv ℝ (fun y ↦ F y i) x‖ ≤ ‖p‖ * B := fun x ↦ by
      rw [hφ]
      exact (p.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
    refine ⟨h1, ?_, ?_⟩
    · simp_rw [h1]
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 ?_
      refine IntegrableOn.of_bound (h2.fderiv_apply ℝ _).measure_lt_top
        (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
        (‖p‖ * B * ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ ι)‖) (ae_of_all _ fun x ↦ ?_)
      exact (fderiv ℝ (fun y ↦ F y i) x).le_of_opNorm_le (h4 x) _
    · simp_rw [h1]
      exact integral_fderiv_apply_eq_zero h3 h2 h4 _
  unfold vdiv
  rw [integral_finsetSum _ fun i _ ↦ (key i).2.1]
  exact Finset.sum_eq_zero fun i _ ↦ (key i).2.2

/-- The product rule for the divergence. -/
lemma vdiv_smul {φ : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    vdiv (fun y ↦ φ y • F y) x = φ x * vdiv F x + fderiv ℝ φ x (F x) := by
  have h : fderiv ℝ (fun y ↦ φ y • F y) x
      = φ x • fderiv ℝ F x + (fderiv ℝ φ x).smulRight (F x) := fderiv_fun_smul hφ hF
  have h2 : fderiv ℝ φ x (F x) = ∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (F x)]
    simp [mul_comm]
  rw [vdiv, vdiv, h, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp

/-- The divergence is the trace of the derivative. -/
lemma vdiv_eq_trace (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    vdiv F x = LinearMap.trace ℝ _ (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  simp [vdiv, EuclideanSpace.inner_single_left]

/-- The divergence of a field is a measurable function. -/
lemma measurable_vdiv (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Measurable (vdiv F) := by
  unfold vdiv
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (measurable_fderiv_apply_const ℝ F _)

/-- The divergence is at most the dimension times the norm of the derivative. -/
lemma abs_vdiv_le {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι} {B : ℝ}
    (h : ‖fderiv ℝ F x‖ ≤ B) : |vdiv F x| ≤ Fintype.card ι * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ ↦ ?_).trans_eq (by simp)
  refine (PiLp.norm_apply_le (fderiv ℝ F x (EuclideanSpace.single i 1)) i).trans ?_
  simpa using (fderiv ℝ F x).le_of_opNorm_le h (EuclideanSpace.single i 1)

omit [DecidableEq ι] in
/-- The trace of an operator is at most the dimension times its norm. -/
lemma abs_trace_le {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {B : ℝ} (h : ‖L‖ ≤ B) :
    |LinearMap.trace ℝ _ L.toLinearMap| ≤ Fintype.card ι * B := by
  classical
  have := abs_vdiv_le (F := L) (x := 0) (B := B) (by rw [L.fderiv]; exact h)
  rwa [vdiv_eq_trace, L.fderiv] at this

/-- Integration by parts against the weight: `∫ w^k div G = 2k ∫ w^{k-1} ⟨x, G⟩`. -/
lemma integral_vdiv_mul_wt {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hGm : Measurable G)
    {r B s : ℝ} (hr : 0 ≤ r) (hs : s < r ^ 2)
    (hG : ∀ x, ‖x‖ < r → DifferentiableAt ℝ G x) (hGB : ∀ x, ‖x‖ < r → ‖G x‖ ≤ B)
    (hDB : ∀ x, ‖x‖ < r → ‖fderiv ℝ G x‖ ≤ B) {k : ℕ} (hk : 2 ≤ k) :
    ∫ x, vdiv G x * wt s k x = 2 * k * ∫ x, ⟪x, G x⟫ * wt s (k - 1) x := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  set F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ wt s k x • G x with hFdef
  have hout : ∀ x : EuclideanSpace ℝ ι, s < ‖x‖ ^ 2 → F =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x hx
    have ho : IsOpen {y : EuclideanSpace ℝ ι | s < ‖y‖ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [hFdef]
    rw [wt_eq_zero hk0 (le_of_lt hy), zero_smul]
  have hcases : ∀ x : EuclideanSpace ℝ ι, ‖x‖ < r ∨ s < ‖x‖ ^ 2 := fun x ↦
    (lt_or_ge ‖x‖ r).imp_right fun h ↦ hs.trans_le (pow_le_pow_left₀ hr h 2)
  have hw : ∀ x : EuclideanSpace ℝ ι, DifferentiableAt ℝ (wt s k) x := fun x ↦
    (hasFDerivAt_wt s hk x).differentiableAt
  have hFd : Differentiable ℝ F := fun x ↦ by
    rcases hcases x with h | h
    · exact (hw x).smul (hG x h)
    · exact (differentiableAt_const (0 : EuclideanSpace ℝ ι)).congr_of_eventuallyEq (hout x h)
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ ι) r)
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp only [hFdef]
    rw [wt_eq_zero hk0 (hs.le.trans (pow_le_pow_left₀ hr hx.le 2)), zero_smul]
  have hFB : ∀ x, ‖fderiv ℝ F x‖
      ≤ (r ^ 2) ^ k * |B| + 2 * k * (r ^ 2) ^ (k - 1) * r * |B| := by
    intro x
    rcases hcases x with h | h
    · have hd : fderiv ℝ F x
          = wt s k x • fderiv ℝ G x + (fderiv ℝ (wt s k) x).smulRight (G x) :=
        fderiv_fun_smul (hw x) (hG x h)
      rw [hd, (hasFDerivAt_wt s hk x).fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (wt_nonneg _ _ _)]
        exact mul_le_mul (wt_le hs.le (sq_nonneg _) _ _) ((hDB x h).trans (le_abs_self _))
          (norm_nonneg _) (by positivity)
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm, norm_mul,
          norm_neg, Real.norm_of_nonneg (wt_nonneg _ _ _),
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k)]
        refine mul_le_mul ?_ ((hGB x h).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (wt_le hs.le (sq_nonneg _) _ _)
          (by positivity)) h.le (norm_nonneg _) (by positivity)
    · rw [(hout x h).fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity
  have h0 := integral_vdiv_eq_zero hFd hFc hFB
  have hpt : ∀ x, vdiv F x
      = vdiv G x * wt s k x - 2 * k * (⟪x, G x⟫ * wt s (k - 1) x) := by
    intro x
    rcases hcases x with h | h
    · rw [hFdef, vdiv_smul (hw x) (hG x h), (hasFDerivAt_wt s hk x).fderiv]
      simp
      ring
    · have h1 : vdiv F x = 0 := by
        rw [vdiv, (hout x h).fderiv_eq]
        simp
      rw [h1, wt_eq_zero hk0 h.le, wt_eq_zero hk1 h.le]
      ring
  have hi1 : Integrable fun x ↦ vdiv G x * wt s k x :=
    integrable_mul_wt (measurable_vdiv G).aestronglyMeasurable hr hs
      (fun x hx ↦ abs_vdiv_le (hDB x hx)) hk0
  have hi2 : Integrable fun x ↦ ⟪x, G x⟫ * wt s (k - 1) x := by
    refine integrable_mul_wt (Measurable.inner measurable_id hGm).aestronglyMeasurable hr hs
      (B := r * |B|) (fun x hx ↦ ?_) hk1
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hx.le ((hGB x hx).trans (le_abs_self _)) (norm_nonneg _) hr)
  simp_rw [hpt] at h0
  rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul] at h0
  linarith

end CLS.UniqueContinuation
