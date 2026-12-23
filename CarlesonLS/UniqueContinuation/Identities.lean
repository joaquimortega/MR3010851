/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.UniqueContinuation.Data
public import CarlesonLS.UniqueContinuation.Frequency
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The identities of the frequency function

For the reduced problem, the functions `H`, `D`, `K`, `Y`, `G` of the parameter `s` satisfy the
hypotheses of `CLS.UniqueContinuation.FrequencyData`, unless `H` vanishes somewhere.
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace Gradient

namespace CLS.UniqueContinuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation:max "ℝ^" ι:max => EuclideanSpace ℝ ι

/-! ### Integrable functions and the integrals -/

/-- `f` is measurable and bounded on the ball of radius `r`. -/
def MeasBddOnBall (r : ℝ) (f : ℝ^ι → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ x, ‖x‖ < r → |f x| ≤ B

omit [DecidableEq ι] in
/-- A product of measurable functions bounded on the ball is of the same kind. -/
lemma MeasBddOnBall.mul {r : ℝ} {f g : ℝ^ι → ℝ} (hf : MeasBddOnBall r f)
    (hg : MeasBddOnBall r g) : MeasBddOnBall r fun x ↦ f x * g x := by
  obtain ⟨hm, B, hB⟩ := hf
  obtain ⟨hm', B', hB'⟩ := hg
  refine ⟨hm.mul hm', B * B', fun x hx ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB x hx) (hB' x hx) (abs_nonneg _) ((abs_nonneg _).trans (hB x hx))

omit [DecidableEq ι] in
/-- `|x|²` is bounded on the ball of radius `r ≥ 0`. -/
private lemma measBddOnBall_norm_sq (r : ℝ) : MeasBddOnBall r fun x : ℝ^ι ↦ ‖x‖ ^ 2 := by
  refine ⟨(continuous_norm.pow 2).measurable, r ^ 2, fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx.le 2

/-- `H(s) = ∫ μ u² w²`. -/
noncomputable def intH (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (s : ℝ) : ℝ :=
  ∫ x, muF M x * u x ^ 2 * wt s 2 x

/-- `D(s) = ∫ q w³`. -/
noncomputable def intD (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (s : ℝ) : ℝ :=
  ∫ x, qF M u x * wt s 3 x

/-- `K(s) = ∫ V u² w³`. -/
noncomputable def intK (V u : ℝ^ι → ℝ) (s : ℝ) : ℝ := ∫ x, V x * u x ^ 2 * wt s 3 x

/-- `Y(s) = ∫ u y w²`. -/
noncomputable def intY (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (s : ℝ) : ℝ :=
  ∫ x, u x * yF M u x * wt s 2 x

/-- `G(s) = ∫ (y² / μ) w²`. -/
noncomputable def intG (M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι) (u : ℝ^ι → ℝ) (s : ℝ) : ℝ :=
  ∫ x, yF M u x ^ 2 / muF M x * wt s 2 x

namespace Reduced

variable {M : ℝ^ι → ℝ^ι →L[ℝ] ℝ^ι} {V u : ℝ^ι → ℝ} {r C : ℝ} (h : Reduced M V u r C)
include h

/-! ### The divergences -/

/-- The derivative of the flux `M∇u`. -/
private lemma hasFDerivAt_flux (x : ℝ^ι) :
    HasFDerivAt (fun y ↦ M y (∇ u y))
      ((M x).comp (fderiv ℝ (∇ u) x) + (fderiv ℝ M x).flip (∇ u x)) x :=
  (h.differentiable_M x).hasFDerivAt.clm_apply (h.differentiable_grad x).hasFDerivAt

/-- The derivative of the flux `M∇u` is bounded on the ball. -/
private lemma norm_fderiv_flux_le {x : ℝ^ι} (hx : ‖x‖ < r) :
    ‖fderiv ℝ (fun y ↦ M y (∇ u y)) x‖ ≤ 3 / 2 * C + C * C := by
  have hC := h.C_nonneg
  rw [(h.hasFDerivAt_flux x).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    refine (h.norm_apply_le hx _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((fderiv ℝ (∇ u) x).le_of_opNorm_le (h.norm_hess x hx) v) (by norm_num)
  · exact (h.norm_fderiv_M_flip_le hx _).trans
      (mul_le_mul_of_nonneg_left (h.norm_grad x hx) hC)

/-- The flux `M∇u` is bounded on the ball. -/
private lemma norm_flux_le {x : ℝ^ι} (hx : ‖x‖ < r) : ‖M x (∇ u x)‖ ≤ 3 / 2 * C :=
  (h.norm_apply_le hx _).trans (mul_le_mul_of_nonneg_left (h.norm_grad x hx) (by norm_num))

/-- The equation: `div (M∇u) = -V u`. -/
private lemma vdiv_flux {x : ℝ^ι} (hx : ‖x‖ < r) : vdiv (fun y ↦ M y (∇ u y)) x = -(V x * u x) := by
  linarith [h.equation x hx]

/-- `⟨x, M∇u⟩ = y`. -/
private lemma inner_flux_self (x : ℝ^ι) : ⟪x, M x (∇ u x)⟫ = yF M u x :=
  (h.symm x x (∇ u x)).symm

/-- The divergence of the first field: `div (u M∇u) = q - V u²`. -/
private lemma vdiv_field₁ {x : ℝ^ι} (hx : ‖x‖ < r) :
    vdiv (fun y ↦ u y • M y (∇ u y)) x = qF M u x - V x * u x ^ 2 := by
  rw [vdiv_smul (h.differentiable_u x) (h.hasFDerivAt_flux x).differentiableAt,
    h.vdiv_flux hx, ← inner_gradient_left, real_inner_comm, qF]
  ring

/-- The derivative of `Mx` is bounded on the ball. -/
private lemma norm_fderiv_Mx_le {x : ℝ^ι} (hx : ‖x‖ < r) :
    ‖fderiv ℝ (fun y ↦ M y y) x‖ ≤ 3 / 2 + C := by
  rw [(h.hasFDerivAt_Mx x).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (h.norm_apply_le hx)
  · refine (h.norm_fderiv_M_flip_le hx _).trans ?_
    exact mul_le_of_le_one_right h.C_nonneg (hx.le.trans h.r_le_one)

/-- `div (Mx) = d μ + O(|x|)`. -/
private lemma abs_vdiv_Mx_sub {x : ℝ^ι} (hx : ‖x‖ < r) :
    |vdiv (fun y ↦ M y y) x - Fintype.card ι * muF M x| ≤ 3 * Fintype.card ι * C * ‖x‖ := by
  have hd : M x + (fderiv ℝ M x).flip x = 1 + (M x - 1) + (fderiv ℝ M x).flip x := by abel
  rw [vdiv_eq_trace, (h.hasFDerivAt_Mx x).fderiv, hd]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_add,
    LinearMap.trace_one, finrank_euclideanSpace]
  have h1 := abs_le.1 (abs_trace_le (h.norm_sub_one x hx))
  have h2 := abs_le.1 (abs_trace_le (h.norm_fderiv_M_flip_le hx x))
  have h3 := abs_le.1 (h.abs_muF_sub_one hx)
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3.1 hn
  have h5 := mul_le_mul_of_nonneg_left h3.2 hn
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The divergence of the second field: `div (u² Mx) = u² div (Mx) + 2 u y`. -/
private lemma vdiv_field₂ (x : ℝ^ι) :
    vdiv (fun y ↦ u y ^ 2 • M y y) x
      = u x ^ 2 * vdiv (fun y ↦ M y y) x + 2 * (u x * yF M u x) := by
  have h1 : HasFDerivAt (fun y ↦ u y ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
    simpa using (h.differentiable_u x).hasFDerivAt.pow 2
  rw [vdiv_smul h1.differentiableAt (h.hasFDerivAt_Mx x).differentiableAt, h1.fderiv,
    smul_apply, ← inner_gradient_left, real_inner_comm, yF, smul_eq_mul]
  ring

/-- The Hessian of `u` is symmetric. -/
private lemma inner_hess_symm (x v w : ℝ^ι) :
    ⟪fderiv ℝ (∇ u) x v, w⟫ = ⟪v, fderiv ℝ (∇ u) x w⟫ := by
  have h2 : ContDiff ℝ ∞ (fderiv ℝ u) := h.contDiff_u.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x := (h2.differentiable (by simp)) x
  have key : ∀ a b : ℝ^ι, ⟪fderiv ℝ (∇ u) x a, b⟫ = fderiv ℝ (fderiv ℝ u) x a b := by
    intro a b
    have e1 : HasFDerivAt (fun y ↦ ⟪∇ u y, b⟫)
        ((innerSL ℝ b).comp (fderiv ℝ (∇ u) x)) x := by
      refine ((innerSL ℝ b).hasFDerivAt.comp x
        (h.differentiable_grad x).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)
      simp
    have e2 : HasFDerivAt (fun y ↦ ⟪∇ u y, b⟫)
        ((fderiv ℝ (fderiv ℝ u) x).flip b) x := by
      have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
      simp only [ContinuousLinearMap.comp_zero, zero_add] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ inner_gradient_left)
    have := congr($(e1.unique e2) a)
    simpa [real_inner_comm] using this
  have hs : IsSymmSndFDerivAt ℝ u x :=
    h.contDiff_u.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  rw [key, real_inner_comm, key, hs.eq]

/-- The derivative of `q = ⟨M∇u, ∇u⟩`. -/
private lemma hasFDerivAt_qF (x : ℝ^ι) :
    ∃ Dq : ℝ^ι →L[ℝ] ℝ, HasFDerivAt (qF M u) Dq x ∧
      ∀ v, Dq v = 2 * ⟪M x (∇ u x), fderiv ℝ (∇ u) x v⟫
        + ⟪fderiv ℝ M x v (∇ u x), ∇ u x⟫ := by
  refine ⟨_, (h.hasFDerivAt_flux x).inner ℝ (h.differentiable_grad x).hasFDerivAt, fun v ↦ ?_⟩
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, add_apply, ContinuousLinearMap.flip_apply,
    inner_add_left]
  have e1 := real_inner_comm (∇ u x) (M x (fderiv ℝ (∇ u) x v))
  have e2 := h.symm x (∇ u x) (fderiv ℝ (∇ u) x v)
  linarith

/-- The divergence of the third field `T`; the second derivatives of `u` cancel. -/
private lemma fderiv_fieldT {x : ℝ^ι} (hx : ‖x‖ < r) :
    DifferentiableAt ℝ (fieldT M u) x ∧
      vdiv (fieldT M u) x
        = qF M u x * LinearMap.trace ℝ _ (fderiv ℝ (fieldU M) x).toLinearMap
        + ⟪fderiv ℝ M x (fieldU M x) (∇ u x), ∇ u x⟫
        - 2 * ⟪fderiv ℝ (fieldU M) x (M x (∇ u x)), ∇ u x⟫
        + 2 * ⟪fieldU M x, ∇ u x⟫ * (V x * u x) := by
  obtain ⟨L, hL, -⟩ := h.exists_hasFDerivAt_fieldU hx
  obtain ⟨Dq, hq, hqv⟩ := h.hasFDerivAt_qF x
  have hP := (hL.inner ℝ (h.differentiable_grad x).hasFDerivAt).const_mul 2
  have hFl := (h.hasFDerivAt_flux x).differentiableAt
  have h1 := hq.differentiableAt.smul hL.differentiableAt
  have h2 := hP.differentiableAt.smul hFl
  refine ⟨h1.sub h2, ?_⟩
  have hsub : vdiv (fieldT M u) x = vdiv (fun y ↦ qF M u y • fieldU M y) x
      - vdiv (fun y ↦ (2 * ⟪fieldU M y, ∇ u y⟫) • M y (∇ u y)) x := by
    have h3 : fderiv ℝ (fieldT M u) x = fderiv ℝ (fun y ↦ qF M u y • fieldU M y) x
        - fderiv ℝ (fun y ↦ (2 * ⟪fieldU M y, ∇ u y⟫) • M y (∇ u y)) x := fderiv_sub h1 h2
    simp only [vdiv, h3, sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
  rw [hsub, vdiv_smul hq.differentiableAt hL.differentiableAt,
    vdiv_smul hP.differentiableAt hFl, hq.fderiv, hqv, hP.fderiv, h.vdiv_flux hx, vdiv_eq_trace,
    hL.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
  have h4 : ⟪fieldU M x, fderiv ℝ (∇ u) x (M x (∇ u x))⟫
      = ⟪M x (∇ u x), fderiv ℝ (∇ u) x (fieldU M x)⟫ := by
    rw [← h.inner_hess_symm, real_inner_comm]
  rw [h4]
  ring

/-- `div T = (d - 2) q + O(|x|) (|∇u|² + u²)`. -/
private lemma abs_vdiv_fieldT_sub {x : ℝ^ι} (hx : ‖x‖ < r) :
    |vdiv (fieldT M u) x - (Fintype.card ι - 2) * qF M u x|
      ≤ C * (72 * Fintype.card ι + 150) * ‖x‖ * (‖∇ u x‖ ^ 2 + u x ^ 2) := by
  obtain ⟨L, hL, hL1⟩ := h.exists_hasFDerivAt_fieldU hx
  rw [(h.fderiv_fieldT hx).2, hL.fderiv]
  have hC := h.C_nonneg
  set g := ∇ u x
  set E := L - 1 with hE
  have hLE : L = 1 + E := by rw [hE]; abel
  have hq : qF M u x = ⟪M x g, g⟫ := rfl
  have hq0 : 0 ≤ qF M u x := by
    have := (h.inner_bounds hx g).1
    rw [hq]
    nlinarith [sq_nonneg ‖g‖]
  have hq2 : qF M u x ≤ 2 * ‖g‖ ^ 2 := (h.inner_bounds hx g).2
  set τ := LinearMap.trace ℝ _ L.toLinearMap with hτ
  set τE := LinearMap.trace ℝ _ E.toLinearMap with hτE
  have htr : τ = Fintype.card ι + τE := by
    rw [hτ, hτE, hLE]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_add,
      LinearMap.trace_one, finrank_euclideanSpace]
  have hLq : ⟪L (M x g), g⟫ = qF M u x + ⟪E (M x g), g⟫ := by
    rw [hLE, add_apply, one_apply_eq_self, inner_add_left, hq]
  have heq : qF M u x * τ + ⟪fderiv ℝ M x (fieldU M x) g, g⟫ - 2 * ⟪L (M x g), g⟫
        + 2 * ⟪fieldU M x, g⟫ * (V x * u x) - (Fintype.card ι - 2) * qF M u x
      = qF M u x * τE + ⟪fderiv ℝ M x (fieldU M x) g, g⟫ - 2 * ⟪E (M x g), g⟫
        + 2 * ⟪fieldU M x, g⟫ * (V x * u x) := by
    rw [htr, hLq]
    ring
  rw [heq]
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hU := h.norm_fieldU_le hx
  have h1 : |qF M u x * τE| ≤ 72 * Fintype.card ι * C * ‖x‖ * ‖g‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hq0]
    refine (mul_le_mul hq2 (abs_trace_le hL1) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h2 : |⟪fderiv ℝ M x (fieldU M x) g, g⟫| ≤ 3 * C * ‖x‖ * ‖g‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 : ‖fderiv ℝ M x (fieldU M x) g‖ ≤ C * (3 * ‖x‖) * ‖g‖ :=
      (fderiv ℝ M x (fieldU M x)).le_of_opNorm_le
        (((fderiv ℝ M x).le_of_opNorm_le (h.norm_fderiv_M x hx) _).trans
          (mul_le_mul_of_nonneg_left hU hC)) g
    exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans_eq (by ring)
  have h3 : |⟪E (M x g), g⟫| ≤ 54 * C * ‖x‖ * ‖g‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h4 : ‖E (M x g)‖ ≤ 36 * C * ‖x‖ * (3 / 2 * ‖g‖) :=
      (E.le_of_opNorm_le hL1 _).trans
        (mul_le_mul_of_nonneg_left (h.norm_apply_le hx g) (by positivity))
    exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans_eq (by ring)
  have h4 : |2 * ⟪fieldU M x, g⟫ * (V x * u x)| ≤ 3 * C * ‖x‖ * (‖g‖ ^ 2 + u x ^ 2) := by
    have h5 : |⟪fieldU M x, g⟫| ≤ 3 * ‖x‖ * ‖g‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    have h6 : |V x * u x| ≤ C * |u x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h.abs_V x hx) (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_two]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 zero_le_two) h6 (abs_nonneg _)
      (by positivity)).trans ?_
    have h7 : 2 * ‖g‖ * |u x| ≤ ‖g‖ ^ 2 + u x ^ 2 := by
      simpa [sq_abs] using two_mul_le_add_sq ‖g‖ |u x|
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 3 * C * ‖x‖)
    linarith
  have h5 := abs_le.1 h1
  have h6 := abs_le.1 h2
  have h7 := abs_le.1 h3
  have h8 := abs_le.1 h4
  have h9 : 0 ≤ C * ‖x‖ * u x ^ 2 := by positivity
  have : 0 ≤ C * ‖x‖ * ‖g‖ ^ 2 := by positivity
  have h11 : 0 ≤ Fintype.card ι * (C * ‖x‖ * u x ^ 2) := mul_nonneg hn h9
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-! ### Integrable functions -/

/-- A measurable function bounded on the ball is integrable against the weights. -/
lemma integrable_wt {f : ℝ^ι → ℝ} (hf : MeasBddOnBall r f) {s : ℝ} (hs : s < r ^ 2) {k : ℕ}
    (hk : k ≠ 0) : Integrable fun x ↦ f x * wt s k x := by
  obtain ⟨hm, B, hB⟩ := hf
  exact integrable_mul_wt hm.aestronglyMeasurable h.r_pos.le hs hB hk

/-- `u` is bounded on the ball. -/
private lemma bdd_u : MeasBddOnBall r u := ⟨h.continuous_u.measurable, C, h.abs_u⟩

/-- `V` is bounded on the ball. -/
private lemma bdd_V : MeasBddOnBall r V := ⟨h.continuous_V.measurable, C, h.abs_V⟩

/-- `u²` is bounded on the ball. -/
lemma bdd_u_sq : MeasBddOnBall r fun x ↦ u x ^ 2 := by
  simpa [sq] using h.bdd_u.mul h.bdd_u

/-- `μ` is bounded on the ball. -/
lemma bdd_muF : MeasBddOnBall r (muF M) :=
  ⟨h.measurable_muF, 2, fun x hx ↦ by
    rw [abs_of_pos (h.muF_pos hx)]
    exact (h.muF_bounds hx).2⟩

/-- `q` is bounded on the ball. -/
private lemma bdd_qF : MeasBddOnBall r (qF M u) := by
  refine ⟨h.continuous_qF.measurable, 3 / 2 * C * C, fun x hx ↦ ?_⟩
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.norm_flux_le hx) (h.norm_grad x hx)
    (norm_nonneg _) (mul_nonneg (by norm_num) h.C_nonneg))

/-- `|y| ≤ (3/2) C` on the ball. -/
private lemma abs_yF_le {x : ℝ^ι} (hx : ‖x‖ < r) : |yF M u x| ≤ 3 / 2 * C := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine mul_le_mul ((h.norm_apply_le hx x).trans ?_) (h.norm_grad x hx) (norm_nonneg _)
    (by norm_num)
  linarith [hx.le.trans h.r_le_one]

/-- `y` is bounded on the ball. -/
private lemma bdd_yF : MeasBddOnBall r (yF M u) :=
  ⟨h.continuous_yF.measurable, 3 / 2 * C, fun _ hx ↦ h.abs_yF_le hx⟩

/-- `y²/μ` is bounded on the ball. -/
private lemma bdd_yF_sq_div : MeasBddOnBall r fun x ↦ yF M u x ^ 2 / muF M x := by
  refine ⟨(h.continuous_yF.measurable.pow_const 2).div h.measurable_muF,
    (3 / 2 * C) ^ 2 * 2, fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (h.muF_pos hx).le), div_eq_mul_inv]
  refine mul_le_mul ?_ (h.inv_muF_le hx) (inv_nonneg.2 (h.muF_pos hx).le) (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_yF_le hx) 2

/-- `div (Mx)` is bounded on the ball. -/
private lemma bdd_vdiv_Mx : MeasBddOnBall r (vdiv fun y ↦ M y y) :=
  ⟨measurable_vdiv _, _, fun _ hx ↦ abs_vdiv_le (h.norm_fderiv_Mx_le hx)⟩

/-! ### The derivatives in `s` and the identities -/

/-- `H' = 2 ∫ μ u² w`. -/
lemma hasDerivAt_intH {s : ℝ} (hs : s < r ^ 2) :
    HasDerivAt (intH M u) (2 * ∫ x, muF M x * u x ^ 2 * wt s 1 x) s := by
  obtain ⟨hm, B, hB⟩ := h.bdd_muF.mul h.bdd_u_sq
  exact_mod_cast hasDerivAt_integral_mul_wt hm.aestronglyMeasurable h.r_pos.le hs hB le_rfl

/-- `D' = 3 ∫ q w²`. -/
lemma hasDerivAt_intD {s : ℝ} (hs : s < r ^ 2) :
    HasDerivAt (intD M u) (3 * ∫ x, qF M u x * wt s 2 x) s := by
  obtain ⟨hm, B, hB⟩ := h.bdd_qF
  exact_mod_cast hasDerivAt_integral_mul_wt hm.aestronglyMeasurable h.r_pos.le hs hB
    (k := 3) (by norm_num)

/-- `K' = 3 ∫ V u² w²`. -/
lemma hasDerivAt_intK {s : ℝ} (hs : s < r ^ 2) :
    HasDerivAt (intK V u) (3 * ∫ x, V x * u x ^ 2 * wt s 2 x) s := by
  obtain ⟨hm, B, hB⟩ := h.bdd_V.mul h.bdd_u_sq
  exact_mod_cast hasDerivAt_integral_mul_wt hm.aestronglyMeasurable h.r_pos.le hs hB
    (k := 3) (by norm_num)

/-- On the ball, the support of the weight lies in the ball. -/
lemma norm_lt_of_wt {s : ℝ} (hs : s < r ^ 2) {k : ℕ} (hk : k ≠ 0) {x : ℝ^ι}
    (hx : wt s k x ≠ 0) : ‖x‖ < r :=
  norm_lt_of_wt_ne_zero hk h.r_pos.le hs.le hx

/-- Two integrals against the weight agree if the integrands agree on the ball. -/
private lemma integral_wt_congr {f g : ℝ^ι → ℝ} {s : ℝ} (hs : s < r ^ 2) {k : ℕ} (hk : k ≠ 0)
    (hfg : ∀ x, ‖x‖ < r → f x = g x) :
    ∫ x, f x * wt s k x = ∫ x, g x * wt s k x := by
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : wt s k x = 0
  · simp [hx]
  · simp only [hfg x (h.norm_lt_of_wt hs hk hx)]

/-- **Identity 1**: `D - K = 6 Y`. -/
lemma intD_sub_intK {s : ℝ} (hs : s < r ^ 2) : intD M u s - intK V u s = 6 * intY M u s := by
  have hC := h.C_nonneg
  have hd : ∀ x, DifferentiableAt ℝ (fun y ↦ u y • M y (∇ u y)) x := fun x ↦
    (h.differentiable_u x).smul (h.hasFDerivAt_flux x).differentiableAt
  have hB : ∀ x, ‖x‖ < r → ‖u x • M x (∇ u x)‖ ≤ C * (3 / 2 * C) := fun x hx ↦ by
    rw [norm_smul]
    exact mul_le_mul (h.abs_u x hx) (h.norm_flux_le hx) (norm_nonneg _) hC
  have hDB : ∀ x, ‖x‖ < r → ‖fderiv ℝ (fun y ↦ u y • M y (∇ u y)) x‖
      ≤ C * (3 / 2 * C + C * C) + C * (3 / 2 * C) := fun x hx ↦ by
    have he : fderiv ℝ (fun y ↦ u y • M y (∇ u y)) x
        = u x • fderiv ℝ (fun y ↦ M y (∇ u y)) x
          + (fderiv ℝ u x).smulRight (M x (∇ u x)) :=
      fderiv_fun_smul (h.differentiable_u x) (h.hasFDerivAt_flux x).differentiableAt
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (h.abs_u x hx) (h.norm_fderiv_flux_le hx) (norm_nonneg _) hC
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      refine mul_le_mul ?_ (h.norm_flux_le hx) (norm_nonneg _) hC
      refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
      rw [← inner_gradient_left]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h.norm_grad x hx) (norm_nonneg _))
  have hm : Measurable fun x ↦ u x • M x (∇ u x) :=
    (Differentiable.continuous fun x ↦ hd x).measurable
  have key := integral_vdiv_mul_wt (s := s) (k := 3) hm h.r_pos.le hs (fun x _ ↦ hd x)
    (B := max (C * (3 / 2 * C)) (C * (3 / 2 * C + C * C) + C * (3 / 2 * C)))
    (fun x hx ↦ (hB x hx).trans (le_max_left _ _))
    (fun x hx ↦ (hDB x hx).trans (le_max_right _ _)) (by norm_num)
  have h1 : ∫ x, vdiv (fun y ↦ u y • M y (∇ u y)) x * wt s 3 x = intD M u s - intK V u s := by
    rw [h.integral_wt_congr hs (by norm_num) (fun x hx ↦ h.vdiv_field₁ hx)]
    simp only [sub_mul, intD, intK]
    exact integral_sub (h.integrable_wt h.bdd_qF hs (by norm_num))
      (h.integrable_wt (h.bdd_V.mul h.bdd_u_sq) hs (by norm_num))
  have h2 : ∫ x, ⟪x, u x • M x (∇ u x)⟫ * wt s (3 - 1) x = intY M u s := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [real_inner_smul_right, h.inner_flux_self]
  rw [h1, h2] at key
  rw [key]
  norm_num

/-- Integration by parts for the second field: `∫ div (u² Mx) w² = 4 ∫ ⟨x, u² Mx⟩ w`. -/
private lemma integral_vdiv_field₂_mul_wt {s : ℝ} (hs : s < r ^ 2) :
    ∫ x, vdiv (fun y ↦ u y ^ 2 • M y y) x * wt s 2 x
      = 4 * ∫ x, ⟪x, u x ^ 2 • M x x⟫ * wt s 1 x := by
  have hC := h.C_nonneg
  have hu2 : ∀ x, HasFDerivAt (fun y ↦ u y ^ 2) ((2 * u x) • fderiv ℝ u x) x := fun x ↦ by
    simpa using (h.differentiable_u x).hasFDerivAt.pow 2
  have hdf : ∀ x, DifferentiableAt ℝ (fun y ↦ u y ^ 2 • M y y) x := fun x ↦
    (hu2 x).differentiableAt.smul (h.hasFDerivAt_Mx x).differentiableAt
  have hMx : ∀ x, ‖x‖ < r → ‖M x x‖ ≤ 3 / 2 := fun x hx ↦
    (h.norm_apply_le hx x).trans (by linarith [hx.le.trans h.r_le_one])
  have hu2b : ∀ x, ‖x‖ < r → ‖u x ^ 2‖ ≤ C ^ 2 := fun x hx ↦ by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.abs_u x hx) 2
  have hB : ∀ x, ‖x‖ < r → ‖u x ^ 2 • M x x‖ ≤ C ^ 2 * (3 / 2) := fun x hx ↦ by
    rw [norm_smul]
    exact mul_le_mul (hu2b x hx) (hMx x hx) (norm_nonneg _) (sq_nonneg _)
  have hDB : ∀ x, ‖x‖ < r → ‖fderiv ℝ (fun y ↦ u y ^ 2 • M y y) x‖
      ≤ C ^ 2 * (3 / 2 + C) + 2 * C * C * (3 / 2) := fun x hx ↦ by
    have he : fderiv ℝ (fun y ↦ u y ^ 2 • M y y) x
        = u x ^ 2 • fderiv ℝ (fun y ↦ M y y) x
          + (fderiv ℝ (fun y ↦ u y ^ 2) x).smulRight (M x x) :=
      fderiv_fun_smul (hu2 x).differentiableAt (h.hasFDerivAt_Mx x).differentiableAt
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (hu2b x hx) (h.norm_fderiv_Mx_le hx) (norm_nonneg _) (sq_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply, (hu2 x).fderiv, norm_smul, norm_mul,
        Real.norm_two]
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h.abs_u x hx) zero_le_two) ?_
        (norm_nonneg _) (by positivity)) (hMx x hx) (norm_nonneg _) (by positivity)
      exact h.norm_fderiv_u_le hx
  have hm : Measurable fun x ↦ u x ^ 2 • M x x :=
    (Differentiable.continuous fun x ↦ hdf x).measurable
  have key := integral_vdiv_mul_wt (s := s) (k := 2) hm h.r_pos.le hs (fun x _ ↦ hdf x)
    (B := max (C ^ 2 * (3 / 2)) (C ^ 2 * (3 / 2 + C) + 2 * C * C * (3 / 2)))
    (fun x hx ↦ (hB x hx).trans (le_max_left _ _))
    (fun x hx ↦ (hDB x hx).trans (le_max_right _ _)) le_rfl
  rw [key]
  norm_num

/-- `s H' - (2 + d/2) H - Y` is half the integral of the error `u² (div (Mx) - d μ) w²`. -/
private lemma deriv_intH_sub_eq {s : ℝ} (hs : s < r ^ 2) :
    s * (2 * ∫ x, muF M x * u x ^ 2 * wt s 1 x) - (2 + Fintype.card ι / 2) * intH M u s
        - intY M u s
      = (∫ x, u x ^ 2 * (vdiv (fun y ↦ M y y) x - Fintype.card ι * muF M x) * wt s 2 x) / 2 := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have key := h.integral_vdiv_field₂_mul_wt hs
  have hadm1 := h.bdd_u_sq.mul h.bdd_vdiv_Mx
  have hadm2 := h.bdd_u.mul h.bdd_yF
  have hadm3 := h.bdd_muF.mul h.bdd_u_sq
  have hadm4 := hadm3.mul (measBddOnBall_norm_sq r)
  set I₁ := ∫ x, u x ^ 2 * vdiv (fun y ↦ M y y) x * wt s 2 x with hI₁
  set I₄ := ∫ x, muF M x * u x ^ 2 * ‖x‖ ^ 2 * wt s 1 x with hI₄
  have h1 : ∫ x, vdiv (fun y ↦ u y ^ 2 • M y y) x * wt s 2 x = I₁ + 2 * intY M u s := by
    rw [hI₁, intY, ← integral_const_mul, ← integral_add (h.integrable_wt hadm1 hs two_ne_zero)
      ((h.integrable_wt hadm2 hs two_ne_zero).const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [h.vdiv_field₂]
    ring
  have h2 : ∫ x, ⟪x, u x ^ 2 • M x x⟫ * wt s 1 x = I₄ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [real_inner_smul_right]
    rw [real_inner_comm (M x x) x, ← muF_mul_sq]
    ring_nf
  rw [h1, h2] at key
  have h3 : s * ∫ x, muF M x * u x ^ 2 * wt s 1 x = intH M u s + I₄ := by
    rw [intH, hI₄, ← integral_const_mul, ← integral_add (h.integrable_wt hadm3 hs two_ne_zero)
      (h.integrable_wt hadm4 hs one_ne_zero)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have := mul_wt (s := s) one_ne_zero x
    simp only [Nat.reduceAdd] at this
    linear_combination (muF M x * u x ^ 2) * this
  have h5 : I₁ - d * intH M u s
      = ∫ x, u x ^ 2 * (vdiv (fun y ↦ M y y) x - d * muF M x) * wt s 2 x := by
    rw [hI₁, intH, ← integral_const_mul, ← integral_sub (h.integrable_wt hadm1 hs two_ne_zero)
      ((h.integrable_wt hadm3 hs two_ne_zero).const_mul d)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [← h5]
  linear_combination 2 * h3 - (1 / 2 : ℝ) * key

/-- The error term in the derivative of `H` is `O(√s H)`. -/
private lemma abs_integral_vdiv_Mx_sub_le {s : ℝ} (hs : s < r ^ 2) :
    |∫ x, u x ^ 2 * (vdiv (fun y ↦ M y y) x - Fintype.card ι * muF M x) * wt s 2 x|
      ≤ 6 * Fintype.card ι * C * √s * intH M u s := by
  have hC := h.C_nonneg
  set d : ℝ := (Fintype.card ι : ℝ)
  have : 0 ≤ d := Nat.cast_nonneg _
  have hadm3 := h.bdd_muF.mul h.bdd_u_sq
  rw [intH, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((h.integrable_wt hadm3 hs two_ne_zero).const_mul _) (ae_of_all _ fun x ↦ ?_)
  by_cases hw : wt s 2 x = 0
  · simp [hw]
  have hx := h.norm_lt_of_wt hs two_ne_zero hw
  have h7 : |vdiv (fun y ↦ M y y) x - d * muF M x| ≤ 3 * d * C * √s :=
    (h.abs_vdiv_Mx_sub hx).trans
      (mul_le_mul_of_nonneg_left (norm_le_sqrt_of_wt_ne_zero two_ne_zero hw) (by positivity))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u x)),
    abs_of_nonneg (wt_nonneg _ _ _)]
  have h9 := mul_le_mul_of_nonneg_right
    (mul_le_mul (h.sq_le_two_mul_muF hx) h7 (abs_nonneg _) (mul_nonneg zero_le_two
      (mul_nonneg (h.muF_pos hx).le (sq_nonneg _)))) (wt_nonneg s 2 x)
  linarith

/-- **Identity 2**: `s H' = (2 + d/2) H + Y + O(√s H)`. -/
lemma abs_deriv_intH_sub {s : ℝ} (hs : s < r ^ 2) :
    |s * (2 * ∫ x, muF M x * u x ^ 2 * wt s 1 x) - (2 + Fintype.card ι / 2) * intH M u s
        - intY M u s| ≤ 3 * Fintype.card ι * C * √s * intH M u s := by
  rw [h.deriv_intH_sub_eq hs, abs_div, abs_two]
  linarith [h.abs_integral_vdiv_Mx_sub_le hs]

/-- The derivative of `q` is bounded on the ball. -/
private lemma norm_fderiv_qF_le {x : ℝ^ι} (hx : ‖x‖ < r) :
    ‖fderiv ℝ (qF M u) x‖ ≤ 2 * (3 / 2 * C) * C + C * C * C := by
  have hC := h.C_nonneg
  obtain ⟨Dq, hq, hqv⟩ := h.hasFDerivAt_qF x
  rw [hq.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hqv]
  have h1 : ‖⟪M x (∇ u x), fderiv ℝ (∇ u) x v⟫‖ ≤ 3 / 2 * C * (C * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (h.norm_flux_le hx)
      ((fderiv ℝ (∇ u) x).le_of_opNorm_le (h.norm_hess x hx) v) (norm_nonneg _)
      (by positivity))
  have h2 : ‖⟪fderiv ℝ M x v (∇ u x), ∇ u x⟫‖ ≤ C * ‖v‖ * C * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul
      ((fderiv ℝ M x v).le_of_opNorm_le_of_le
        ((fderiv ℝ M x).le_of_opNorm_le (h.norm_fderiv_M x hx) v) (h.norm_grad x hx))
      (h.norm_grad x hx) (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Real.norm_two]
  linarith

/-- `|U| ≤ 3` on the ball. -/
private lemma norm_fieldU_le_three {x : ℝ^ι} (hx : ‖x‖ < r) : ‖fieldU M x‖ ≤ 3 :=
  (h.norm_fieldU_le hx).trans (by linarith [hx.le.trans h.r_le_one])

/-- `DU` is bounded on the ball. -/
private lemma norm_fderiv_fieldU_le {x : ℝ^ι} (hx : ‖x‖ < r) :
    ‖fderiv ℝ (fieldU M) x‖ ≤ 1 + 36 * C := by
  have hC := h.C_nonneg
  obtain ⟨L, hL, hL1⟩ := h.exists_hasFDerivAt_fieldU hx
  rw [hL.fderiv]
  have h2 : ‖L - 1‖ ≤ 36 * C :=
    hL1.trans (mul_le_of_le_one_right (by positivity) (hx.le.trans h.r_le_one))
  exact (norm_le_norm_add_norm_sub' L 1).trans (add_le_add ContinuousLinearMap.norm_id_le h2)

/-- The function `2 ⟨U, ∇u⟩` has a bounded derivative on the ball. -/
private lemma norm_fderiv_two_inner_fieldU_le {x : ℝ^ι} (hx : ‖x‖ < r) :
    DifferentiableAt ℝ (fun y ↦ 2 * ⟪fieldU M y, ∇ u y⟫) x ∧
      ‖fderiv ℝ (fun y ↦ 2 * ⟪fieldU M y, ∇ u y⟫) x‖ ≤ 2 * (3 * C + (1 + 36 * C) * C) := by
  have hC := h.C_nonneg
  obtain ⟨L, hL, -⟩ := h.exists_hasFDerivAt_fieldU hx
  have hLn : ‖L‖ ≤ 1 + 36 * C := hL.fderiv ▸ h.norm_fderiv_fieldU_le hx
  have hP := (hL.inner ℝ (h.differentiable_grad x).hasFDerivAt).const_mul 2
  refine ⟨hP.differentiableAt, ?_⟩
  rw [hP.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
  have h1 : ‖⟪fieldU M x, fderiv ℝ (∇ u) x v⟫‖ ≤ 3 * (C * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (h.norm_fieldU_le_three hx)
      ((fderiv ℝ (∇ u) x).le_of_opNorm_le (h.norm_hess x hx) v) (norm_nonneg _)
      (by norm_num))
  have h2 : ‖⟪L v, ∇ u x⟫‖ ≤ (1 + 36 * C) * ‖v‖ * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (L.le_of_opNorm_le hLn v)
      (h.norm_grad x hx) (norm_nonneg _) (by positivity))
  rw [norm_mul, Real.norm_two]
  have := norm_add_le ⟪fieldU M x, fderiv ℝ (∇ u) x v⟫ ⟪L v, ∇ u x⟫
  linarith

/-- The third field `T` and its derivative are bounded on the ball. -/
private lemma exists_bound_fieldT :
    ∃ B : ℝ, (∀ x, ‖x‖ < r → ‖fieldT M u x‖ ≤ B) ∧
      ∀ x, ‖x‖ < r → ‖fderiv ℝ (fieldT M u) x‖ ≤ B := by
  have hC := h.C_nonneg
  have hPb : ∀ x, ‖x‖ < r → ‖2 * ⟪fieldU M x, ∇ u x⟫‖ ≤ 6 * C := fun x hx ↦ by
    rw [norm_mul, Real.norm_two]
    have := (norm_inner_le_norm (𝕜 := ℝ) (fieldU M x) (∇ u x)).trans
      (mul_le_mul (h.norm_fieldU_le_three hx) (h.norm_grad x hx) (norm_nonneg _) (by norm_num))
    linarith
  have hqb : ∀ x, ‖x‖ < r → ‖qF M u x‖ ≤ 3 / 2 * C * C := fun x hx ↦
    (norm_inner_le_norm _ _).trans (mul_le_mul (h.norm_flux_le hx) (h.norm_grad x hx)
      (norm_nonneg _) (by positivity))
  set Bq : ℝ := 2 * (3 / 2 * C) * C + C * C * C
  set BU : ℝ := 1 + 36 * C
  set BP : ℝ := 2 * (3 * C + BU * C)
  have hBq0 : 0 ≤ Bq := by positivity
  have : 0 ≤ BU := by positivity
  have hBP0 : 0 ≤ BP := by positivity
  refine ⟨max (3 / 2 * C * C * 3 + 6 * C * (3 / 2 * C))
    ((3 / 2 * C * C * BU + Bq * 3) + (6 * C * (3 / 2 * C + C * C) + BP * (3 / 2 * C))),
    fun x hx ↦ le_max_of_le_left ?_, fun x hx ↦ le_max_of_le_right ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (hqb x hx) (h.norm_fieldU_le_three hx) (norm_nonneg _) (by positivity)
    · rw [norm_smul]
      exact mul_le_mul (hPb x hx) (h.norm_flux_le hx) (norm_nonneg _) (by positivity)
  obtain ⟨L, hL, -⟩ := h.exists_hasFDerivAt_fieldU hx
  obtain ⟨Dq, hq, -⟩ := h.hasFDerivAt_qF x
  obtain ⟨hP, hDP⟩ := h.norm_fderiv_two_inner_fieldU_le hx
  have hFl := (h.hasFDerivAt_flux x).differentiableAt
  have he : fderiv ℝ (fieldT M u) x
      = (qF M u x • fderiv ℝ (fieldU M) x + (fderiv ℝ (qF M u) x).smulRight (fieldU M x))
        - ((2 * ⟪fieldU M x, ∇ u x⟫) • fderiv ℝ (fun y ↦ M y (∇ u y)) x
          + (fderiv ℝ (fun y ↦ 2 * ⟪fieldU M y, ∇ u y⟫) x).smulRight (M x (∇ u x))) := by
    have e1 : fderiv ℝ (fun y ↦ qF M u y • fieldU M y) x
        = qF M u x • fderiv ℝ (fieldU M) x
          + (fderiv ℝ (qF M u) x).smulRight (fieldU M x) :=
      fderiv_fun_smul hq.differentiableAt hL.differentiableAt
    have e2 : fderiv ℝ (fun y ↦ (2 * ⟪fieldU M y, ∇ u y⟫) • M y (∇ u y)) x
        = (2 * ⟪fieldU M x, ∇ u x⟫) • fderiv ℝ (fun y ↦ M y (∇ u y)) x
          + (fderiv ℝ (fun y ↦ 2 * ⟪fieldU M y, ∇ u y⟫) x).smulRight (M x (∇ u x)) :=
      fderiv_fun_smul hP hFl
    rw [← e1, ← e2]
    exact fderiv_fun_sub (hq.differentiableAt.smul hL.differentiableAt)
      (hP.smul hFl)
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_smul]
    exact mul_le_mul (hqb x hx) (h.norm_fderiv_fieldU_le hx) (norm_nonneg _) (by positivity)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (h.norm_fderiv_qF_le hx) (h.norm_fieldU_le_three hx) (norm_nonneg _) hBq0
  · rw [norm_smul]
    exact mul_le_mul (hPb x hx) (h.norm_fderiv_flux_le hx) (norm_nonneg _) (by positivity)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul hDP (h.norm_flux_le hx) (norm_nonneg _) hBP0

/-- `s D' - (2 + d/2) D - 6 G` is half the integral of `(div T - (d - 2) q) w³`. -/
private lemma deriv_intD_sub_eq {s : ℝ} (hs : s < r ^ 2) :
    s * (3 * ∫ x, qF M u x * wt s 2 x) - (2 + Fintype.card ι / 2) * intD M u s - 6 * intG M u s
      = (∫ x, (vdiv (fieldT M u) x - (Fintype.card ι - 2) * qF M u x) * wt s 3 x) / 2 := by
  set d : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨B, hB, hDB⟩ := h.exists_bound_fieldT
  have key := integral_vdiv_mul_wt (s := s) (k := 3) h.measurable_fieldT h.r_pos.le hs
    (fun x hx ↦ (h.fderiv_fieldT hx).1) hB hDB (by norm_num)
  have hadmT : MeasBddOnBall r (vdiv (fieldT M u)) :=
    ⟨measurable_vdiv _, _, fun x hx ↦ abs_vdiv_le (hDB x hx)⟩
  have hadmq := h.bdd_qF
  have hadm4 := hadmq.mul (measBddOnBall_norm_sq r)
  set I₁ := ∫ x, vdiv (fieldT M u) x * wt s 3 x with hI₁
  set I₄ := ∫ x, qF M u x * ‖x‖ ^ 2 * wt s 2 x with hI₄
  have h2 : ∫ x, ⟪x, fieldT M u x⟫ * wt s (3 - 1) x = I₄ - 2 * intG M u s := by
    have hcongr : ∀ x, ‖x‖ < r → ⟪x, fieldT M u x⟫
        = qF M u x * ‖x‖ ^ 2 - 2 * (yF M u x ^ 2 / muF M x) := fun x hx ↦ by
      have h1 : ⟪fieldU M x, ∇ u x⟫ = (muF M x)⁻¹ * yF M u x := by
        rw [fieldU, real_inner_smul_left, yF]
      rw [fieldT, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        h.inner_fieldU hx, h.inner_flux_self, h1]
      ring
    rw [h.integral_wt_congr hs (by norm_num) hcongr, hI₄, intG, ← integral_const_mul,
      ← integral_sub (h.integrable_wt hadm4 hs two_ne_zero)
        ((h.integrable_wt h.bdd_yF_sq_div hs two_ne_zero).const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Nat.reduceSub]
    ring
  rw [h2] at key
  have h3 : s * ∫ x, qF M u x * wt s 2 x = intD M u s + I₄ := by
    rw [intD, hI₄, ← integral_const_mul, ← integral_add (h.integrable_wt hadmq hs three_ne_zero)
      (h.integrable_wt hadm4 hs two_ne_zero)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have := mul_wt (s := s) two_ne_zero x
    simp only [Nat.reduceAdd] at this
    linear_combination (qF M u x) * this
  have h5 : I₁ - (d - 2) * intD M u s
      = ∫ x, (vdiv (fieldT M u) x - (d - 2) * qF M u x) * wt s 3 x := by
    rw [hI₁, intD, ← integral_const_mul,
      ← integral_sub (h.integrable_wt hadmT hs three_ne_zero)
        ((h.integrable_wt hadmq hs three_ne_zero).const_mul (d - 2))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [← h5]
  push_cast at key
  linear_combination 3 * h3 - (1 / 2 : ℝ) * key

/-- The error term in the derivative of `D` is `O(√s (D + H))`. -/
private lemma abs_integral_vdiv_fieldT_sub_le {s : ℝ} (hs : s < r ^ 2) :
    |∫ x, (vdiv (fieldT M u) x - (Fintype.card ι - 2) * qF M u x) * wt s 3 x|
      ≤ 2 * (C * (72 * Fintype.card ι + 150)) * √s * (intD M u s + intH M u s) := by
  have hC := h.C_nonneg
  set d : ℝ := (Fintype.card ι : ℝ)
  have : 0 ≤ d := Nat.cast_nonneg _
  set k : ℝ := C * (72 * d + 150)
  have hk0 : 0 ≤ k := by positivity
  have hs1 : s ≤ 1 := hs.le.trans (pow_le_one₀ h.r_pos.le h.r_le_one)
  have hadmq := h.bdd_qF
  have hadm3 := h.bdd_muF.mul h.bdd_u_sq
  have hi1 := (h.integrable_wt hadmq hs three_ne_zero).const_mul (2 * k * √s)
  have hi2 := (h.integrable_wt hadm3 hs two_ne_zero).const_mul (2 * k * √s)
  rw [intD, intH, mul_add, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hi1 hi2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi1.add hi2) (ae_of_all _ fun x ↦ ?_)
  by_cases hw : wt s 3 x = 0
  · have hw2 : wt (ι := ι) s 2 x = 0 :=
      (wt_eq_zero_iff two_ne_zero).2 ((wt_eq_zero_iff three_ne_zero).1 hw)
    simp [hw, hw2]
  have hx := h.norm_lt_of_wt hs three_ne_zero hw
  have hxs := norm_le_sqrt_of_wt_ne_zero three_ne_zero hw
  have hg : ‖∇ u x‖ ^ 2 ≤ 2 * qF M u x := by
    have := (h.inner_bounds hx (∇ u x)).1
    rw [qF]
    linarith
  have h7 : |vdiv (fieldT M u) x - (d - 2) * qF M u x|
      ≤ k * √s * (2 * qF M u x + u x ^ 2) := by
    refine (h.abs_vdiv_fieldT_sub hx).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxs hk0) (by linarith) (by positivity)
      (by positivity)
  have hw3 : wt s 3 x ≤ wt s 2 x := by
    rw [wt_succ s 2 x]
    refine mul_le_of_le_one_right (wt_nonneg _ _ _) (max_le ?_ zero_le_one)
    linarith [sq_nonneg ‖x‖]
  have h9 : u x ^ 2 * wt s 3 x ≤ 2 * (muF M x * u x ^ 2) * wt s 2 x :=
    mul_le_mul (h.sq_le_two_mul_muF hx) hw3 (wt_nonneg _ _ _)
      (mul_nonneg zero_le_two (mul_nonneg (h.muF_pos hx).le (sq_nonneg _)))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg _ _ _)]
  refine (mul_le_mul_of_nonneg_right h7 (wt_nonneg _ _ _)).trans ?_
  have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hk0 (Real.sqrt_nonneg s))
  linarith

/-- **Identity 3**: `s D' = (2 + d/2) D + 6 G + O(√s (D + H))`. -/
lemma abs_deriv_intD_sub {s : ℝ} (hs : s < r ^ 2) :
    |s * (3 * ∫ x, qF M u x * wt s 2 x) - (2 + Fintype.card ι / 2) * intD M u s
        - 6 * intG M u s|
      ≤ C * (72 * Fintype.card ι + 150) * √s * (intD M u s + intH M u s) := by
  rw [h.deriv_intD_sub_eq hs, abs_div, abs_two]
  linarith [h.abs_integral_vdiv_fieldT_sub_le hs]

/-- `H` is nonnegative. -/
lemma intH_nonneg {s : ℝ} (hs : s < r ^ 2) : 0 ≤ intH M u s := by
  refine integral_nonneg fun x ↦ ?_
  by_cases hw : wt s 2 x = 0
  · simp [hw]
  have hx := h.norm_lt_of_wt hs two_ne_zero hw
  exact mul_nonneg (mul_nonneg (h.muF_pos hx).le (sq_nonneg _)) (wt_nonneg _ _ _)

/-- `D` is nonnegative. -/
lemma intD_nonneg {s : ℝ} (hs : s < r ^ 2) : 0 ≤ intD M u s := by
  refine integral_nonneg fun x ↦ ?_
  by_cases hw : wt s 3 x = 0
  · simp [hw]
  have hx := h.norm_lt_of_wt hs three_ne_zero hw
  refine mul_nonneg ?_ (wt_nonneg _ _ _)
  exact le_trans (by positivity) (h.inner_bounds hx (∇ u x)).1

/-- `G` is nonnegative. -/
lemma intG_nonneg {s : ℝ} (hs : s < r ^ 2) : 0 ≤ intG M u s := by
  refine integral_nonneg fun x ↦ ?_
  by_cases hw : wt s 2 x = 0
  · simp [hw]
  have hx := h.norm_lt_of_wt hs two_ne_zero hw
  exact mul_nonneg (div_nonneg (sq_nonneg _) (h.muF_pos hx).le) (wt_nonneg _ _ _)

/-- **Estimate 4**: `|K| ≤ C s H`. -/
lemma abs_intK_le {s : ℝ} (hs : s < r ^ 2) :
    |intK V u s| ≤ 2 * C * s * intH M u s := by
  have hC := h.C_nonneg
  have hi := (h.integrable_wt (h.bdd_muF.mul h.bdd_u_sq) hs two_ne_zero).const_mul (2 * C * s)
  rw [intK, intH, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun x ↦ ?_)
  by_cases hw : wt s 3 x = 0
  · have hw2 : wt (ι := ι) s 2 x = 0 :=
      (wt_eq_zero_iff two_ne_zero).2 ((wt_eq_zero_iff three_ne_zero).1 hw)
    simp [hw, hw2]
  have hx := h.norm_lt_of_wt hs three_ne_zero hw
  have hs0 : 0 ≤ s :=
    (sq_nonneg ‖x‖).trans (not_le.1 fun hle ↦ hw ((wt_eq_zero_iff three_ne_zero).2 hle)).le
  have hw3 : wt s 3 x ≤ wt s 2 x * s := by
    rw [wt_succ s 2 x]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [sq_nonneg ‖x‖]) hs0) (wt_nonneg _ _ _)
  have h8 := h.sq_le_two_mul_muF hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u x)),
    abs_of_nonneg (wt_nonneg _ _ _)]
  refine (mul_le_mul (mul_le_mul (h.abs_V x hx) h8 (sq_nonneg _) hC) hw3 (wt_nonneg _ _ _)
    (mul_nonneg hC (mul_nonneg zero_le_two
      (mul_nonneg (h.muF_pos hx).le (sq_nonneg _))))).trans_eq ?_
  ring

/-- **Estimate 4'**: `|K'| ≤ C H`. -/
lemma abs_deriv_intK_le {s : ℝ} (hs : s < r ^ 2) :
    |3 * ∫ x, V x * u x ^ 2 * wt s 2 x| ≤ 6 * C * intH M u s := by
  have hC := h.C_nonneg
  have hi := (h.integrable_wt (h.bdd_muF.mul h.bdd_u_sq) hs two_ne_zero).const_mul (2 * C)
  have h1 : |∫ x, V x * u x ^ 2 * wt s 2 x| ≤ 2 * C * intH M u s := by
    rw [intH, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun x ↦ ?_)
    by_cases hw : wt s 2 x = 0
    · simp [hw]
    have hx := h.norm_lt_of_wt hs two_ne_zero hw
    have h8 := h.sq_le_two_mul_muF hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u x)),
      abs_of_nonneg (wt_nonneg _ _ _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (h.abs_V x hx) h8 (sq_nonneg _) hC)
      (wt_nonneg _ _ _)).trans_eq ?_
    ring
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- **Estimate 5**: Cauchy–Schwarz, `Y² ≤ H G`. -/
lemma intY_sq_le {s : ℝ} (hs : s < r ^ 2) : intY M u s ^ 2 ≤ intH M u s * intG M u s := by
  have i1 := h.integrable_wt (h.bdd_muF.mul h.bdd_u_sq) hs two_ne_zero
  have i2 := h.integrable_wt (h.bdd_u.mul h.bdd_yF) hs two_ne_zero
  have i3 := h.integrable_wt h.bdd_yF_sq_div hs two_ne_zero
  have key : ∀ t : ℝ, 0 ≤ intH M u s * (t * t) + (-2 * intY M u s) * t + intG M u s := by
    intro t
    have i4 := i1.const_mul (t * t)
    have i5 := i2.const_mul (-2 * t)
    have e : intH M u s * (t * t) + (-2 * intY M u s) * t + intG M u s
        = ∫ x, (t * t) * (muF M x * u x ^ 2 * wt s 2 x)
          + (-2 * t) * (u x * yF M u x * wt s 2 x) + yF M u x ^ 2 / muF M x * wt s 2 x := by
      rw [integral_add, integral_add i4 i5, integral_const_mul, integral_const_mul]
      · simp only [intH, intY, intG]
        ring
      · exact i4.add i5
      · exact i3
    rw [e]
    refine integral_nonneg fun x ↦ ?_
    by_cases hw : wt s 2 x = 0
    · simp [hw]
    have hx := h.norm_lt_of_wt hs two_ne_zero hw
    have hmu := h.muF_pos hx
    have e2 : (t * t) * (muF M x * u x ^ 2 * wt s 2 x)
          + (-2 * t) * (u x * yF M u x * wt s 2 x) + yF M u x ^ 2 / muF M x * wt s 2 x
        = (t * muF M x * u x - yF M u x) ^ 2 / muF M x * wt s 2 x := by
      field_simp
      ring
    exact (mul_nonneg (div_nonneg (sq_nonneg _) hmu.le) (wt_nonneg _ _ _)).trans_eq e2.symm
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

end Reduced

end CLS.UniqueContinuation
