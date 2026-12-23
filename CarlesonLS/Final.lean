/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BL.Manifold.Bridge
public import CarlesonLS.Remarks
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Coordinates

/-!
# The main theorems, with the definitions of the paper in coordinates

The statements use only definitions of Mathlib and of this project: the Laplacian and the volume are
those of the introduction of the paper, in coordinates (`CarlesonLS.BL.Coordinates`), and the space
`E_L`, the Carleson sequences, the Logvinenko–Sereda sequences and the relatively dense sequences
are defined in `CarlesonLS.Defs`. `M` is a compact Riemannian manifold without boundary of dimension
`m ≥ 1`, with its Riemannian distance. It is connected, because the distance is finite.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold Riemannian.Tensor
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace Gradient

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M] {V : Measure M}

section Congruence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {W : Measure X}
  {F F' : ℝ → Submodule ℝ (X → ℝ)}

omit [MetricSpace X] in
/-- Carleson sequences depend only on the spaces with `L ≥ 1`. -/
private theorem isCarleson_congr (h : ∀ L : ℝ, 1 ≤ L → F L = F' L) (μ : ℝ → Measure X) :
    IsCarleson W F μ ↔ IsCarleson W F' μ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun L hL ↦ by rw [h L hL]

omit [MetricSpace X] in
/-- Logvinenko–Sereda sequences depend only on the spaces with `L ≥ 1`. -/
private theorem isLogvinenkoSereda_congr (h : ∀ L : ℝ, 1 ≤ L → F L = F' L) (A : ℝ → Set X) :
    IsLogvinenkoSereda W F A ↔ IsLogvinenkoSereda W F' A :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun L hL ↦ by rw [h L hL]

/-- The condition on balls depends only on the spaces with `L ≥ 1`. -/
private theorem ballCondition_congr (h : ∀ L : ℝ, 1 ≤ L → F L = F' L) (μ : ℝ → Measure X)
    (c : ℝ) : BallCondition F μ c ↔ BallCondition F' μ c :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun L hL ↦ by rw [h L hL]

omit [MetricSpace X] in
/-- The Plancherel–Pólya inequality depends only on the spaces with `L ≥ 1`. -/
private theorem plancherelPolya_congr (h : ∀ L : ℝ, 1 ≤ L → F L = F' L)
    (Z : BL.TriangularFamily X) : BL.PlancherelPolya W F Z ↔ BL.PlancherelPolya W F' Z :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun L hL ↦ by rw [h L hL]

end Congruence

omit [IsRiemannianManifold I M] [Nonempty M] in
/-- The space `E_L` in coordinates is the space of the spectral system. -/
theorem spectralSpace_eq {S : BL.SpectralSystem M (riemannianVolume I M)} (h : S.IsLaplace I)
    {L : ℝ} (hL : 0 ≤ L) : spectralSpace I M L = S.E (√L) := by
  have hsq : √L ^ 2 = L := Real.sq_sqrt hL
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro u ⟨hu, l, hl0, hlL, heig⟩
    rw [h.E_eq]
    refine Submodule.subset_span ⟨hu, √l, Real.sqrt_nonneg _, Real.sqrt_le_sqrt hlL, fun x ↦ ?_⟩
    rw [Real.sq_sqrt hl0, ← BL.laplacian_eq hu]
    exact heig x
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.subset_span ⟨h.contMDiff i, S.lam i ^ 2, sq_nonneg _,
      (pow_le_pow_left₀ (S.lam_nonneg i) hi 2).trans_eq hsq, fun x ↦ ?_⟩
    rw [BL.laplacian_eq (h.contMDiff i)]
    exact h.laplaceBeltrami_eq i x

omit [CompactSpace M] [IsRiemannianManifold I M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The norm of the gradient in coordinates. -/
theorem gradNorm_eq (f : M → ℝ) (x : M) :
    gradNorm I f x = ‖mgradient I f x‖ := by
  set e := (finBasis ℝ E).euclideanEquivL with he
  set y := e (extChartAt I x x)
  have hsy : e.symm y = extChartAt I x x := e.symm_apply_apply _
  have htgt : e.symm y ∈ (extChartAt I x).target := hsy ▸ mem_extChartAt_target x
  have hx : chartInvMap (I := I) x y = x := by
    rw [chartInvMap_apply, ← he, hsy, extChartAt_to_inv]
  have hgrad : ∀ i, ∇ (fun z ↦ f (chartInvMap (I := I) x z)) y i =
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) (finBasis ℝ E i) := by
    intro i
    have h1 : ∇ (fun z ↦ f (chartInvMap (I := I) x z)) y i =
        ⟪∇ ((f ∘ (extChartAt I x).symm) ∘ e.symm) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      simp only [chartInvMap_apply, Function.comp_def, he]
    rw [h1, gradient, InnerProductSpace.toDual_symm_apply,
      Module.Basis.fderiv_comp_euclideanEquivL_symm_single, ← he, hsy]
  have key := inner_mgradient_eq_matrixBilinearForm (I := I) x (u := f) (v := f) htgt
  rw [hx, real_inner_self_eq_norm_sq, PDE.matrixBilinearForm_apply] at key
  have hG : chartInvGramMatrix (I := I) x x = (BL.metricMatrix I x (extChartAt I x x))⁻¹ := by
    rw [BL.metricMatrix_eq x (mem_extChartAt_target x), extChartAt_to_inv,
      chartInvGramMatrix_def]
  rw [gradNorm, ← Real.sqrt_sq (norm_nonneg (mgradient I f x)), key, hG]
  congr 1
  simp only [dotProduct, Matrix.mulVec, hgrad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

namespace Final

omit [IsRiemannianManifold I M] [Nonempty M] in
variable (I M) in
/-- The Riemannian volume, in the coordinates of the paper, exists and is unique. -/
theorem existsUnique_isVolume : ∃! ν : Measure M, BL.IsVolume I ν :=
  ⟨riemannianVolume I M, BL.isVolume_iff.2 rfl, fun _ h ↦ BL.isVolume_iff.1 h⟩

/-- **Theorem 1.1 (= Theorem 5.6).** The sequence of sets `A` is Logvinenko–Sereda if and only if it
is relatively dense: there is `r > 0` with
`inf_L inf_z vol(A_L ∩ B(z, r/√L)) / vol(B(z, r/√L)) > 0`. -/
theorem theorem11 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L)) :
    IsLogvinenkoSereda V (spectralSpace I M) A ↔ IsRelativelyDense V A := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  rw [isLogvinenkoSereda_congr hE]
  exact theorem56 h hm hA

/-- **Theorem 1.2.** The sequence of measures `μ` is `L²`-Carleson if and only if there is `C > 0`
with `μ_L(B(ξ, 1/√L)) ≤ C vol(B(ξ, 1/√L))` for all `L ≥ 1` and `ξ ∈ M`. -/
theorem theorem12 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) (μ : ℝ → Measure M) :
    IsCarleson V (spectralSpace I M) μ ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ξ : M,
      μ L (Metric.ball ξ (1 / √L)) ≤ ENNReal.ofReal C * V (Metric.ball ξ (1 / √L)) := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  rw [isCarleson_congr hE]
  exact (CLS.theorem42 h hm μ).trans (remark43 h hm μ)

/-- **Theorem 4.2.** The same with `C / k_L`, `k_L = dim E_L`. -/
theorem theorem42 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) (μ : ℝ → Measure M) :
    IsCarleson V (spectralSpace I M) μ ↔ BallCondition (spectralSpace I M) μ 1 := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  rw [isCarleson_congr hE, ballCondition_congr hE]
  exact CLS.theorem42 h hm μ

/-- **Lemma 4.4.** The radius `1/√L` can be replaced by `c/√L`, `0 < c < 1`. -/
theorem lemma44 (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    BallCondition (spectralSpace I M) μ 1 ↔ BallCondition (spectralSpace I M) μ c := by
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  rw [ballCondition_congr hE, ballCondition_congr hE]
  exact CLS.lemma44 h hm μ hc hc1

/-- **Theorem 4.6 (Plancherel–Pólya).** -/
theorem theorem46 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) (Z : BL.TriangularFamily M) :
    (∃ N : ℕ, IsFiniteUnionSeparated N Z) ↔ BL.PlancherelPolya V (spectralSpace I M) Z := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  rw [plancherelPolya_congr hE]
  exact CLS.theorem46 h hm Z

/-- **Proposition 3.4**: `‖∇f‖_∞ ≤ C √k_L √L ‖f‖₂` for `f ∈ E_L`. -/
theorem proposition34 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ spectralSpace I M L, ∀ z : M,
      gradNorm I f z ≤ C * √(finrank ℝ (spectralSpace I M L)) * √L * √(∫ x, f x ^ 2 ∂V) := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  obtain ⟨C, hC, hb⟩ := CLS.proposition34 h hm
  refine ⟨C, hC, fun L hL f hf z ↦ ?_⟩
  rw [hE L hL] at hf ⊢
  rw [gradNorm_eq]
  exact hb _ (Real.one_le_sqrt.2 hL) f hf z

variable (I M) in
omit [Nonempty M] in
/-- **Corollary 3.3** (Bernstein's inequality): `‖∇u‖_∞ ≤ C √l ‖u‖_∞` if `Δ u = -l u`. -/
theorem corollary33 : ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (l : ℝ), ContMDiff I 𝓘(ℝ) ∞ u → 0 ≤ l →
    (∀ x, BL.laplacian I u x = -l * u x) → ∀ B : ℝ, (∀ x, |u x| ≤ B) →
      ∀ x, gradNorm I u x ≤ C * √l * B := by
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  obtain ⟨C, hC, hb⟩ := CLS.corollary33 h
  refine ⟨C, hC, fun u l hu hl heig B hB x ↦ ?_⟩
  rw [gradNorm_eq]
  exact hb u l hu hl (fun y ↦ (BL.laplacian_eq hu y) ▸ heig y) B hB x

variable (I M) in
/-- `‖∇f‖_∞ ≤ C √L ‖f‖_∞` for `f ∈ E_L`: the inequality that the paper states as a conjecture. -/
theorem bernstein_sup (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ spectralSpace I M L, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x, gradNorm I f x ≤ C * √L * B := by
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  obtain ⟨C, hC, hb⟩ := exists_bernstein_sup h hm
  refine ⟨C, hC, fun L hL f hf B hB x ↦ ?_⟩
  rw [hE L hL] at hf
  rw [gradNorm_eq]
  exact hb _ (Real.one_le_sqrt.2 hL) f hf B hB x

/-- **Proposition 5.7.** Functions of `E_L` concentrated in the ball `B(ξ, R₀/√L)`. -/
theorem proposition57 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ C₁ : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ ∀ (ξ : M) (L : ℝ), 1 ≤ L → ∃ f ∈ spectralSpace I M L,
      ∫ x, f x ^ 2 ∂V = 1 ∧ ∫ x in (Metric.ball ξ (R₀ / √L))ᶜ, f x ^ 2 ∂V < ε ∧
      ∀ A : Set M, MeasurableSet A → ∫ x in A, f x ^ 2 ∂V ≤
        C₁ * (V.real (A ∩ Metric.ball ξ (R₀ / √L)) / V.real (Metric.ball ξ (R₀ / √L))) + ε := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  have hE : ∀ L : ℝ, 1 ≤ L → spectralSpace I M L = S.E (√L) := fun L hL ↦
    spectralSpace_eq h (zero_le_one.trans hL)
  obtain ⟨R₀, C₁, hR, hC, hp⟩ := CLS.proposition57 h hm hε
  refine ⟨R₀, C₁, hR, hC, fun ξ L hL ↦ ?_⟩
  rw [hE L hL]
  exact hp ξ _ (Real.one_le_sqrt.2 hL)

omit [IsRiemannianManifold I M] [Nonempty M] in
/-- **Section 2, (3)**, with the error `o(L^{m/2})`:
`dim E_L = vol(M) σ_m (2π)^{-m} L^{m/2} + o(L^{m/2})`. -/
theorem tendsto_finrank (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (spectralSpace I M L) : ℝ) / √L ^ finrank ℝ E) atTop
      (𝓝 (V.real Set.univ * weylConstant (finrank ℝ E))) := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  refine (CLS.tendsto_finrank h hm).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with L hL
  rw [spectralSpace_eq h hL]

omit [Nonempty M] in
/-- The zeros of a function of `E_L`, `f ≠ 0`, are a null set. The paper does not state it, but it
is necessary for Theorem 1.1 when `L` is bounded. -/
theorem measure_zeros (hV : BL.IsVolume I V) {L : ℝ} (hL : 0 ≤ L) {f : M → ℝ}
    (hf : f ∈ spectralSpace I M L) (hf0 : f ≠ 0) : V {x | f x = 0} = 0 := by
  obtain rfl := BL.isVolume_iff.1 hV
  obtain ⟨S, h⟩ := BL.exists_isLaplace I M
  rw [spectralSpace_eq h hL] at hf
  exact volume_zeros_of_mem h hf hf0

end Final

end CLS
