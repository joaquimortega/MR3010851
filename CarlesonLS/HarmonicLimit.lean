/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Limits of harmonic functions for rescaled metrics (Lemma 5.9 and Remark 5.10)

If `H_n` is harmonic for a metric `g_n` on an open set of `ℝ^d`, the metrics and their first
derivatives converge to those of the Euclidean metric, and `H_n → H` locally uniformly, then `H` is
harmonic. The proof is the one of the paper: `H` is weakly harmonic, and Weyl's lemma.
-/

@[expose] public section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology

namespace CLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `∑_i ∂_i (∑_j A_{ij} ∂_j u)` for a matrix of functions `A`. -/
noncomputable def divForm (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ ∑ j, A y i j * fderiv ℝ u y (EuclideanSpace.single j 1)) x
    (EuclideanSpace.single i 1)

/-- The Laplacian of the metric `g` in the coordinates of `ℝ^d`:
`Δ_g u = |g|^{-1/2} ∑ ∂_i (|g|^{1/2} g^{ij} ∂_j u)`. -/
noncomputable def metricLaplacian (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (√(g x).det)⁻¹ * divForm (fun y ↦ √(g y).det • (g y)⁻¹) u x

section Helpers

variable {X Y : Type*} [TopologicalSpace X] [UniformSpace Y] {Ω : Set X} {F : ℕ → X → Y} {f : X → Y}

/-- Locally uniform convergence on an open set to a continuous function gives joint
convergence in the index and the point. -/
private lemma tendsto_prod_of_locallyUniformlyOn (hΩ : IsOpen Ω)
    (h : TendstoLocallyUniformlyOn F f atTop Ω) (hf : ContinuousOn f Ω) {x : X} (hx : x ∈ Ω) :
    Tendsto (fun q : ℕ × X ↦ F q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h x hx
  rw [hΩ.nhdsWithin_eq hx] at h1
  exact ((hf.continuousAt (hΩ.mem_nhds hx)).tendsto.comp tendsto_snd).congr_uniformity h1

/-- Joint convergence in the index and the point gives locally uniform convergence. -/
private lemma locallyUniformlyOn_of_tendsto_prod (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (h : ∀ x ∈ Ω, Tendsto (fun q : ℕ × X ↦ F q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn F f atTop Ω := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx ↦ ?_
  rw [hΩ.nhdsWithin_eq hx]
  exact (((hf.continuousAt (hΩ.mem_nhds hx)).tendsto.comp tendsto_snd).prodMk_nhds
    (h x hx)).mono_right (nhds_le_uniformity _)

end Helpers

omit [DecidableEq ι] in
/-- A function which is `C¹` at the points of its topological support is `C¹`. -/
private lemma contDiff_of_contDiffAt_tsupport {g : EuclideanSpace ℝ ι → ℝ}
    (h : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 g x) : ContDiff ℝ 1 g := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ tsupport g
  · exact h x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)

omit [DecidableEq ι] in
/-- The directional derivatives of a smooth function are `C¹`. -/
private lemma contDiff_one_fderiv_apply {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (v : EuclideanSpace ℝ ι) : ContDiff ℝ 1 fun x ↦ fderiv ℝ φ x v :=
  ((hφ.of_le (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞)).fderiv_right
    (m := 1) le_rfl).clm_apply contDiff_const

/-- The product of a function continuous on an open set `Ω` with a continuous function supported
in a compact subset of `Ω` is integrable. -/
private lemma integrable_mul_of_tsupport_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {Ω K : Set X} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {a b : X → ℝ}
    (ha : ContinuousOn a Ω) (hb : Continuous b) (hbK : tsupport b ⊆ K) :
    Integrable (fun x ↦ a x * b x) μ := by
  have hsub : tsupport (fun x ↦ a x * b x) ⊆ tsupport b := tsupport_mul_subset_right
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hK.of_isClosed_subset (isClosed_tsupport _) (hsub.trans hbK))
  refine continuous_of_tsupport fun x hx ↦ ?_
  exact (ha.continuousAt (hΩ.mem_nhds (hKΩ (hbK (hsub hx))))).mul hb.continuousAt

omit [DecidableEq ι] in
/-- Integration by parts for a function `C¹` on an open set `Ω` against a `C¹` function with
compact support in `Ω`. -/
private lemma integral_mul_fderiv_of_tsupport_subset {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {f g : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ω)
    (v : EuclideanSpace ℝ ι) :
    ∫ x, f x * fderiv ℝ g x v = -∫ x, fderiv ℝ f x v * g x := by
  have hg' : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsg' : tsupport (fun x ↦ fderiv ℝ g x v) ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ v
  have hf' : ContinuousOn (fun x ↦ fderiv ℝ f x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have key : ∀ a b : EuclideanSpace ℝ ι → ℝ, ContinuousOn a Ω → Continuous b →
      tsupport b ⊆ tsupport g → Integrable fun x ↦ a x * b x :=
    fun _ _ ↦ integrable_mul_of_tsupport_subset hΩ hc hs
  have h1 := key _ _ hf' hg.continuous subset_rfl
  have h2 := key _ _ hf.continuousOn hg' hsg'
  have h3 := key _ _ hf.continuousOn hg.continuous subset_rfl
  have hsub : tsupport (fun x ↦ f x * g x) ⊆ tsupport g := tsupport_mul_subset_right
  have hfg : ContDiff ℝ 1 fun x ↦ f x * g x :=
    contDiff_of_contDiffAt_tsupport fun x hx ↦
      (hf.contDiffAt (hΩ.mem_nhds (hs (hsub hx)))).mul hg.contDiffAt
  have hder : ∀ x, fderiv ℝ (fun y ↦ f y * g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
    intro x
    by_cases hx : x ∈ tsupport g
    · rw [fderiv_fun_mul ((hf.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt one_ne_zero)
        (hg.differentiable one_ne_zero x)]
      simp [mul_comm]
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hsub h)), fderiv_of_notMem_tsupport ℝ hx,
        image_eq_zero_of_notMem_tsupport hx]
      simp
  have hzero : ∫ x, fderiv ℝ (fun y ↦ f y * g y) x v = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun x ↦ f x * g x) (g := fun _ ↦ (1 : ℝ))
      (by simp only [mul_one, hder]; exact h2.add h1) (by simp) (by simpa using h3)
      (fun x _ ↦ hfg.differentiable one_ne_zero x) (fun _ _ ↦ differentiableAt_const _)
    simpa using h.symm
  simp_rw [hder] at hzero
  rw [integral_add h2 h1] at hzero
  linarith

/-- The operator `∑ ∂_i (A_{ij} ∂_j ·)` is adjoint to the one of the transposed matrix. -/
private lemma integral_mul_divForm_transpose_eq {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G φ : EuclideanSpace ℝ ι → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) Ω) (hG : ContDiffOn ℝ 2 G Ω)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, G x * divForm (fun y ↦ (A y).transpose) φ x = ∫ x, φ x * divForm A G x := by
  set e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i 1
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  have hdφ : ∀ i, ContDiff ℝ 1 fun x ↦ fderiv ℝ φ x (e i) := fun i ↦
    contDiff_one_fderiv_apply hφ (e i)
  have hdG : ∀ j, ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ G x (e j)) Ω := fun j ↦
    (hG.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const
  -- the functions `g i j = A_{ij} ∂_i φ`
  set g : ι → ι → EuclideanSpace ℝ ι → ℝ := fun i j x ↦ A x i j * fderiv ℝ φ x (e i) with hg_def
  have hsg : ∀ i j, tsupport (g i j) ⊆ tsupport φ := fun i j ↦
    (tsupport_mul_subset_right (f := fun x ↦ A x i j)).trans (tsupport_fderiv_apply_subset ℝ (e i))
  have hg : ∀ i j, ContDiff ℝ 1 (g i j) := fun i j ↦
    contDiff_of_contDiffAt_tsupport fun x hx ↦
      ((hA i j).contDiffAt (hΩ.mem_nhds (hs (hsg i j hx)))).mul (hdφ i).contDiffAt
  have hgc : ∀ i j, HasCompactSupport (g i j) := fun i j ↦
    hc.of_isClosed_subset (isClosed_tsupport _) (hsg i j)
  have hX : ∀ i, ContDiffOn ℝ 1 (fun x ↦ ∑ j, A x i j * fderiv ℝ G x (e j)) Ω := fun i ↦
    ContDiffOn.sum fun j _ ↦ (hA i j).mul (hdG j)
  -- integrability
  have key : ∀ a b : EuclideanSpace ℝ ι → ℝ, ContinuousOn a Ω → Continuous b →
      tsupport b ⊆ tsupport φ → Integrable fun x ↦ a x * b x :=
    fun _ _ ↦ integrable_mul_of_tsupport_subset hΩ hc hs
  have hdg : ∀ i j, Continuous fun x ↦ fderiv ℝ (g i j) x (e j) := fun i j ↦
    ((hg i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsdg : ∀ i j, tsupport (fun x ↦ fderiv ℝ (g i j) x (e j)) ⊆ tsupport φ := fun i j ↦
    (tsupport_fderiv_apply_subset ℝ (e j)).trans (hsg i j)
  have hint1 : ∀ i j, Integrable fun x ↦ G x * fderiv ℝ (g i j) x (e j) := fun i j ↦
    key _ _ hG.continuousOn (hdg i j) (hsdg i j)
  have hint2 : ∀ i j, Integrable fun x ↦ fderiv ℝ G x (e j) * g i j x := fun i j ↦
    key _ _ (hdG j).continuousOn (hg i j).continuous (hsg i j)
  have hint3 : ∀ i, Integrable fun x ↦
      fderiv ℝ (fun y ↦ ∑ j, A y i j * fderiv ℝ G y (e j)) x (e i) * φ x := fun i ↦
    key _ _ (((hX i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
      hφ.continuous subset_rfl
  -- the left-hand side
  have hL : ∀ x, G x * divForm (fun y ↦ (A y).transpose) φ x =
      ∑ j, ∑ i, G x * fderiv ℝ (g i j) x (e j) := by
    intro x
    rw [divForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change G x * fderiv ℝ (fun y ↦ ∑ i, g i j y) x (e j) = _
    rw [fderiv_fun_sum fun i _ ↦ (hg i j).differentiable one_ne_zero x, sum_apply,
      Finset.mul_sum]
  have hR : ∀ x, φ x * divForm A G x =
      ∑ i, fderiv ℝ (fun y ↦ ∑ j, A y i j * fderiv ℝ G y (e j)) x (e i) * φ x := by
    intro x
    rw [divForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint1 i j,
    integral_finsetSum _ fun i _ ↦ hint3 i]
  simp_rw [integral_finsetSum _ fun i _ ↦ hint1 i _]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ j, ∫ x, G x * fderiv ℝ (g i j) x (e j) = -∫ x, fderiv ℝ G x (e j) * g i j x :=
    fun j ↦ integral_mul_fderiv_of_tsupport_subset hΩ (hG.of_le one_le_two) (hg i j) (hgc i j)
      ((hsg i j).trans hs) (e j)
  have h2 := integral_mul_fderiv_of_tsupport_subset hΩ (hX i) hφ1 hc hs (e i)
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun j _ ↦ hint2 i j]
  have h3 : ∀ x, ∑ j, fderiv ℝ G x (e j) * g i j x =
      (∑ j, A x i j * fderiv ℝ G x (e j)) * fderiv ℝ φ x (e i) := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hg_def]; ring
  simp_rw [h3]
  rw [h2, neg_neg]

/-- The operator of the transposed matrix applied to `φ`, expanded by the Leibniz rule:
`∑_{ij} (B_{ij} ∂_j ∂_i φ + ∂_i φ ∂_j B_{ij})`. -/
private noncomputable def expandedDivForm (B : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, ∑ i, (B x i j *
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) +
    fderiv ℝ φ x (EuclideanSpace.single i 1) *
      fderiv ℝ (fun y ↦ B y i j) x (EuclideanSpace.single j 1))

/-- The product `H · ∑ ∂_i (B_{ji} ∂_j φ)` in expanded form. It is supported in the support
of `φ`. -/
private lemma mul_divForm_transpose_eq_indicator {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {B : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hB : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ B x i j) Ω)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω)
    (H : EuclideanSpace ℝ ι → ℝ) :
    (fun x ↦ H x * divForm (fun y ↦ (B y).transpose) φ x) =
      (tsupport φ).indicator fun x ↦ H x * expandedDivForm B φ x := by
  ext x
  by_cases hx : x ∈ tsupport φ
  · rw [Set.indicator_of_mem hx]
    have hBd : ∀ i j, DifferentiableAt ℝ (fun y ↦ B y i j) x := fun i j ↦
      ((hB i j).contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt one_ne_zero
    refine congrArg (H x * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    change fderiv ℝ (fun y ↦ ∑ i, B y i j * fderiv ℝ φ y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) = _
    have hd : ∀ i, DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x :=
      fun i ↦ (contDiff_one_fderiv_apply hφ _).differentiable one_ne_zero x
    rw [fderiv_fun_sum (A := fun i y ↦ B y i j * fderiv ℝ φ y (EuclideanSpace.single i 1))
      fun i _ ↦ (hBd i j).mul (hd i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fun_mul (hBd i j) (hd i)]
    simp
  · rw [Set.indicator_of_notMem hx, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun j _ ↦ ?_)
    have h0 : (fun y ↦ ∑ i, (B y).transpose j i * fderiv ℝ φ y (EuclideanSpace.single i 1))
        =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp [fderiv_of_notMem_tsupport ℝ hy]
    rw [h0.fderiv_eq]
    simp

/-- The expanded form is continuous where the coefficients and their derivatives are. -/
private lemma continuousOn_mul_expandedDivForm {s : Set (EuclideanSpace ℝ ι)}
    {B : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {H φ : EuclideanSpace ℝ ι → ℝ} (hH : ContinuousOn H s)
    (hB0 : ∀ i j, ContinuousOn (fun x ↦ B x i j) s)
    (hB1 : ∀ i j, ContinuousOn (fderiv ℝ fun x ↦ B x i j) s) (hφ : ContDiff ℝ ∞ φ) :
    ContinuousOn (fun x ↦ H x * expandedDivForm B φ x) s := by
  refine hH.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun i _ ↦ ?_)
  have h1 := contDiff_one_fderiv_apply hφ (EuclideanSpace.single i 1)
  exact ((hB0 i j).mul ((h1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn).add
    (h1.continuous.continuousOn.mul ((hB1 i j).clm_apply continuousOn_const))

/-- If `H_n → H₀` and `A^n → A₀` with the first derivatives, locally uniformly, then the expanded
forms converge uniformly on compact subsets. -/
private lemma tendstoUniformlyOn_mul_expandedDivForm {Ω K : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {A₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {G : ℕ → EuclideanSpace ℝ ι → ℝ} {G₀ φ : EuclideanSpace ℝ ι → ℝ}
    (hA₀ : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A₀ x i j) Ω)
    (hA0 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ A n x i j) (fun x ↦ A₀ x i j) atTop Ω)
    (hA1 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fun y ↦ A n y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ A₀ y i j) x) atTop Ω)
    (hG₀ : ContinuousOn G₀ Ω) (hlim : TendstoLocallyUniformlyOn G G₀ atTop Ω)
    (hφ : ContDiff ℝ ∞ φ) :
    TendstoUniformlyOn (fun n x ↦ G n x * expandedDivForm (A n) φ x)
      (fun x ↦ G₀ x * expandedDivForm A₀ φ x) atTop K := by
  have hA₀c : ∀ i j, ContinuousOn (fun x ↦ A₀ x i j) Ω := fun i j ↦ (hA₀ i j).continuousOn
  have hA₀d : ∀ i j, ContinuousOn (fderiv ℝ fun x ↦ A₀ x i j) Ω := fun i j ↦
    (hA₀ i j).continuousOn_fderiv_of_isOpen hΩ le_rfl
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (TendstoLocallyUniformlyOn.mono ?_ hKΩ)
  refine locallyUniformlyOn_of_tendsto_prod hΩ
    (continuousOn_mul_expandedDivForm hG₀ hA₀c hA₀d hφ) fun x hx ↦ ?_
  have hsnd : ∀ {f : EuclideanSpace ℝ ι → ℝ}, Continuous f →
      Tendsto (fun q : ℕ × EuclideanSpace ℝ ι ↦ f q.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    fun hf ↦ (hf.tendsto x).comp tendsto_snd
  refine (tendsto_prod_of_locallyUniformlyOn hΩ hlim hG₀ hx).mul
    (tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦ ?_)
  have h1 := contDiff_one_fderiv_apply hφ (EuclideanSpace.single i 1)
  refine ((tendsto_prod_of_locallyUniformlyOn hΩ (hA0 i j) (hA₀c i j) hx).mul
    (hsnd ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
      ((hsnd h1.continuous).mul ?_)
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.tendsto _).comp
    (tendsto_prod_of_locallyUniformlyOn hΩ (hA1 i j) (hA₀d i j) hx)

/-- **Remark 5.10**, in weak form. Let `A^n → A₀` and `H_n → H` locally uniformly, `A^n` with its
first derivatives, with `∑ ∂_i (A^n_{ij} ∂_j H_n) = 0`. Then `H` is a weak solution of the
equation of the limit matrix `A₀`. -/
theorem integral_mul_divForm_transpose_eq_zero_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {A : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {A₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G : ℕ → EuclideanSpace ℝ ι → ℝ}
    {G₀ : EuclideanSpace ℝ ι → ℝ}
    (hA : ∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A n x i j) Ω)
    (hA₀ : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A₀ x i j) Ω)
    (hA0 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ A n x i j) (fun x ↦ A₀ x i j) atTop Ω)
    (hA1 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fun y ↦ A n y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ A₀ y i j) x) atTop Ω)
    (hG : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (G n) Ω)
    (hdiv : ∀ᶠ n in atTop, ∀ x ∈ Ω, divForm (A n) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop Ω) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, G₀ x * divForm (fun y ↦ (A₀ y).transpose) φ x = 0 := by
  set K := tsupport φ
  have hKc : IsCompact K := hc
  have hG₀ : ContinuousOn G₀ Ω :=
    hlim.continuousOn (hG.mono fun n hn ↦ hn.continuousOn).frequently
  have hunif := tendstoUniformlyOn_mul_expandedDivForm hΩ hKc hs hA₀ hA0 hA1 hG₀ hlim hφ
  have hind : ∀ (B : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (H : EuclideanSpace ℝ ι → ℝ),
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ B x i j) Ω) →
      (fun x ↦ H x * divForm (fun y ↦ (B y).transpose) φ x) =
        K.indicator fun x ↦ H x * expandedDivForm B φ x :=
    fun B H hB ↦ mul_divForm_transpose_eq_indicator hΩ hB hφ hs H
  -- the integrals against `A n` vanish
  have hzero : ∀ᶠ n in atTop, ∫ x, G n x * divForm (fun y ↦ (A n y).transpose) φ x = 0 := by
    filter_upwards [hA, hG, hdiv] with n hAn hGn hd
    rw [integral_mul_divForm_transpose_eq hΩ hAn hGn hφ hc hs]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hd x (hs hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hlimint : Tendsto (fun n ↦ ∫ x, G n x * divForm (fun y ↦ (A n y).transpose) φ x) atTop
      (𝓝 (∫ x, G₀ x * divForm (fun y ↦ (A₀ y).transpose) φ x)) := by
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
      ((continuousOn_mul_expandedDivForm hG₀ (fun i j ↦ (hA₀ i j).continuousOn)
        (fun i j ↦ (hA₀ i j).continuousOn_fderiv_of_isOpen hΩ le_rfl) hφ).mono hs)
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ ↦ C + 1)
      ?_ ?_ ?_ ?_
    · filter_upwards [hA, hG] with n hAn hGn
      rw [hind (A n) (G n) hAn, aestronglyMeasurable_indicator_iff hKc.measurableSet]
      refine ContinuousOn.aestronglyMeasurable_of_isCompact ?_ hKc hKc.measurableSet
      exact continuousOn_mul_expandedDivForm (hGn.continuousOn.mono hs)
        (fun i j ↦ (hAn i j).continuousOn.mono hs)
        (fun i j ↦ ((hAn i j).continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hs) hφ
    · filter_upwards [hA, Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos] with n hAn hn
      refine Eventually.of_forall fun x ↦ ?_
      rw [congrFun (hind (A n) (G n) hAn) x, norm_indicator_eq_indicator_norm]
      refine Set.indicator_le_indicator' fun hx ↦ ?_
      have h1 := (hn x hx).le
      rw [dist_comm, dist_eq_norm] at h1
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hC x hx) h1)
    · exact (integrable_indicator_iff hKc.measurableSet).2
        (integrableOn_const hKc.measure_lt_top.ne)
    · refine Eventually.of_forall fun x ↦ ?_
      rw [congrFun (hind A₀ G₀ hA₀) x]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        refine (hunif.tendsto_at hx).congr' ?_
        filter_upwards [hA] with n hAn
        rw [congrFun (hind (A n) (G n) hAn) x, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hA] with n hAn
        rw [congrFun (hind (A n) (G n) hAn) x, Set.indicator_of_notMem hx]
  exact tendsto_nhds_unique hlimint (tendsto_const_nhds.congr' (hzero.mono fun n hn ↦ hn.symm))

/-- The limit of solutions of `∑ ∂_i (A^n_{ij} ∂_j H_n) = 0` is harmonic if `A^n → 1` with its first
derivatives, locally uniformly. This is the case of Remark 5.10 that is used in the proof of
Proposition 5.11: the limit metric is Euclidean, the metrics are not rescalings of one metric. -/
theorem harmonicOnNhd_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G : ℕ → EuclideanSpace ℝ ι → ℝ}
    {G₀ : EuclideanSpace ℝ ι → ℝ}
    (hA : ∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A n x i j) Ω)
    (hA0 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ A n x i j)
      (fun _ ↦ (1 : Matrix ι ι ℝ) i j) atTop Ω)
    (hA1 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fun y ↦ A n y i j) x)
      (fun _ ↦ 0) atTop Ω)
    (hG : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (G n) Ω)
    (hdiv : ∀ᶠ n in atTop, ∀ x ∈ Ω, divForm (A n) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop Ω) :
    HarmonicOnNhd G₀ Ω := by
  have hG₀ : ContinuousOn G₀ Ω :=
    hlim.continuousOn (hG.mono fun n hn ↦ hn.continuousOn).frequently
  refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := ⟨Ω, hΩ⟩) hG₀).2
    (TauCeti.weaklyHarmonicOn_iff.2 ⟨hG₀.locallyIntegrableOn hΩ.measurableSet, fun φ ↦ ?_⟩)
  have h := integral_mul_divForm_transpose_eq_zero_of_tendsto hΩ (A₀ := fun _ ↦ 1) hA
    (fun _ _ ↦ contDiffOn_const) hA0 (by simpa using hA1) hG hdiv hlim φ.contDiff
    φ.hasCompactSupport φ.tsupport_subset
  have hφ : ContDiff ℝ 2 (φ : EuclideanSpace ℝ ι → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔ : ∀ x, Laplacian.laplacian (φ : EuclideanSpace ℝ ι → ℝ) x =
      divForm (fun _ ↦ (1 : Matrix ι ι ℝ).transpose) φ x := by
    intro x
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (fun y ↦ ∑ j, (1 : Matrix ι ι ℝ).transpose i j *
        fderiv ℝ φ y (EuclideanSpace.single j 1)) =
        fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1) := by
      funext y
      simp [Matrix.one_apply]
    have h2 : DifferentiableAt ℝ (fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ)) x :=
      (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
    rw [h1, fderiv_clm_apply h2 (differentiableAt_const _), iteratedFDeriv_two_apply]
    simp
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [hΔ, smul_eq_mul, mul_comm]

/-- **Lemma 5.9.** Let `g` be a smooth metric on the ball `B(0, ρ)` of `ℝ^d` with `g(0) = 1`, let
`L_n → ∞` and `g_n(z) = g(z / L_n)`. If `H_n` is harmonic for `g_n` in the ball and `H_n → H`
uniformly on compact subsets, then `H` is harmonic in the Euclidean sense. -/
theorem lemma59 {ρ : ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g x i j) (Metric.ball 0 ρ))
    (hpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ, (g x).PosDef) (hg0 : g 0 = 1)
    {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) {G : ℕ → EuclideanSpace ℝ ι → ℝ}
    {G₀ : EuclideanSpace ℝ ι → ℝ} (hG : ∀ n, ContDiffOn ℝ 2 (G n) (Metric.ball 0 ρ))
    (hharm : ∀ n, 1 ≤ l n → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ,
      metricLaplacian (fun y ↦ g ((l n)⁻¹ • y)) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop (Metric.ball 0 ρ)) :
    HarmonicOnNhd G₀ (Metric.ball 0 ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · intro x hx
    simp [Metric.ball_eq_empty.2 hρ] at hx
  set Ω := Metric.ball (0 : EuclideanSpace ℝ ι) ρ
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ Ω := Metric.mem_ball_self hρ
  set B : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun y ↦ √(g y).det • (g y)⁻¹
  -- smoothness of `B`
  have hdet : ∀ M : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) Ω) → ContDiffOn ℝ ∞ (fun x ↦ (M x).det) Ω := by
    intro M hM
    simp_rw [Matrix.det_apply]
    exact ContDiffOn.sum fun σ _ ↦ (contDiffOn_prod fun i _ ↦ hM _ _).const_smul _
  have hB : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ B x i j) Ω := by
    intro i j
    have h1 : (fun x ↦ B x i j) =
        fun x ↦ √(g x).det * ((g x).det⁻¹ * ((g x).updateRow j (Pi.single i 1)).det) := by
      funext x
      simp [B, Matrix.inv_def, Matrix.adjugate_apply, Ring.inverse_eq_inv']
    rw [h1]
    refine ((hdet g hg).sqrt fun x hx ↦ (hpos x hx).det_pos.ne').mul
      (((hdet g hg).inv fun x hx ↦ (hpos x hx).det_pos.ne').mul (hdet _ fun a b ↦ ?_))
    rcases eq_or_ne a j with rfl | ha
    · simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact hg a b
  have hB0 : B 0 = 1 := by simp [B, hg0]
  have hmaps : ∀ n, 1 ≤ l n → Set.MapsTo (fun x ↦ (l n)⁻¹ • x) Ω Ω := by
    intro n hn x hx
    rw [mem_ball_zero_iff] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)
  have hl1 : ∀ᶠ n in atTop, 1 ≤ l n := hl.eventually_ge_atTop 1
  -- joint convergence of the rescaled points
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      Tendsto (fun q : ℕ × EuclideanSpace ℝ ι ↦ (l q.1)⁻¹ • q.2) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    intro x
    have h1 := (tendsto_inv_atTop_zero.comp (hl.comp tendsto_fst)).smul
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x))
    rwa [zero_smul] at h1
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  refine harmonicOnNhd_of_tendsto hΩ (A := fun n x ↦ B ((l n)⁻¹ • x)) ?_ ?_ ?_
    (Eventually.of_forall hG) ?_ hlim
  · filter_upwards [hl1] with n hn i j
    exact ((hB i j).of_le (WithTop.coe_le_coe.2 le_top)).comp
      (contDiff_id.const_smul _).contDiffOn (hmaps n hn)
  · intro i j
    refine locallyUniformlyOn_of_tendsto_prod hΩ continuousOn_const fun x _ ↦ ?_
    have h1 := ((hB i j).continuousOn.continuousAt (hΩ.mem_nhds h0)).tendsto.comp (hpt x)
    rwa [hB0] at h1
  · intro i j
    refine locallyUniformlyOn_of_tendsto_prod hΩ continuousOn_const fun x hx ↦ ?_
    have h1 := (((hB i j).continuousOn_fderiv_of_isOpen hΩ (WithTop.coe_le_coe.2 le_top)
      ).continuousAt (hΩ.mem_nhds h0)).tendsto.comp (hpt x)
    have h2 := (tendsto_inv_atTop_zero.comp (hl.comp (tendsto_fst (g := 𝓝 x)))).smul h1
    rw [zero_smul] at h2
    refine h2.congr' ?_
    filter_upwards [hl1.prod_inl (𝓝 x), (show ∀ᶠ y in 𝓝 x, y ∈ Ω from hΩ.mem_nhds hx).prod_inr
      atTop] with q hq hqx
    have hd : DifferentiableAt ℝ (fun y ↦ B y i j) ((l q.1)⁻¹ • q.2) :=
      ((hB i j).contDiffAt (hΩ.mem_nhds (hmaps q.1 hq hqx))).differentiableAt (by simp)
    exact ((hd.hasFDerivAt.comp q.2 ((hasFDerivAt_id q.2).const_smul (l q.1)⁻¹)).fderiv.trans
      (by ext v; simp)).symm
  · filter_upwards [hl1] with n hn x hx
    have h1 := hharm n hn x hx
    rw [metricLaplacian, mul_eq_zero] at h1
    refine h1.resolve_left (inv_ne_zero ?_)
    exact (Real.sqrt_pos.2 (hpos _ (hmaps n hn hx)).det_pos).ne'

end CLS
