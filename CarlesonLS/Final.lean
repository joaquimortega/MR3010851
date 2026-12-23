/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BL.Manifold.Bridge
public import CarlesonLS.Remarks

/-!
# The main theorems, with the definitions of the paper in coordinates

The statements use only definitions of Mathlib and of this project: the Laplacian and the volume are
those of the introduction of the paper, in coordinates (`CarlesonLS.BL.Coordinates`), and the space
`E_L`, the Carleson sequences, the Logvinenko–Sereda sequences and the relatively dense sequences
are defined in `CarlesonLS.Defs`. `M` is a compact Riemannian manifold without boundary of dimension
`m ≥ 1`, with its Riemannian distance. It is connected, because the distance is finite.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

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

omit [IsRiemannianManifold I M] [Nonempty M] in
/-- The space `E_L` in coordinates is the space of the spectral system. -/
theorem spectralSpace_eq {S : BL.SpectralSystem M (riemannianVolume I M)} (h : S.IsLaplace I)
    {L : ℝ} (hL : 0 ≤ L) : spectralSpace I M L = S.E (√L) := by
  sorry

omit [CompactSpace M] [IsRiemannianManifold I M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The norm of the gradient in coordinates. -/
theorem gradNorm_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    gradNorm I f x = ‖mgradient I f x‖ := by
  sorry

namespace Final

/-- **Theorem 1.1 (= Theorem 5.6).** The sequence of sets `A` is Logvinenko–Sereda if and only if it
is relatively dense: there is `r > 0` with
`inf_L inf_z vol(A_L ∩ B(z, r/√L)) / vol(B(z, r/√L)) > 0`. -/
theorem theorem11 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L)) :
    IsLogvinenkoSereda V (spectralSpace I M) A ↔ IsRelativelyDense V A := by
  sorry

/-- **Theorem 1.2.** The sequence of measures `μ` is `L²`-Carleson if and only if there is `C > 0`
with `μ_L(B(ξ, 1/√L)) ≤ C vol(B(ξ, 1/√L))` for all `L ≥ 1` and `ξ ∈ M`. -/
theorem theorem12 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) (μ : ℝ → Measure M) :
    IsCarleson V (spectralSpace I M) μ ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ξ : M,
      μ L (Metric.ball ξ (1 / √L)) ≤ ENNReal.ofReal C * V (Metric.ball ξ (1 / √L)) := by
  sorry

/-- **Theorem 4.2.** The same with `C / k_L`, `k_L = dim E_L`. -/
theorem theorem42 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) (μ : ℝ → Measure M) :
    IsCarleson V (spectralSpace I M) μ ↔ BallCondition (spectralSpace I M) μ 1 := by
  sorry

/-- **Lemma 4.4.** The radius `1/√L` can be replaced by `c/√L`, `0 < c < 1`. -/
theorem lemma44 (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    BallCondition (spectralSpace I M) μ 1 ↔ BallCondition (spectralSpace I M) μ c := by
  sorry

/-- **Theorem 4.6 (Plancherel–Pólya).** -/
theorem theorem46 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) (Z : BL.TriangularFamily M) :
    (∃ N : ℕ, IsFiniteUnionSeparated N Z) ↔ BL.PlancherelPolya V (spectralSpace I M) Z := by
  sorry

/-- **Proposition 3.4**: `‖∇f‖_∞ ≤ C √k_L √L ‖f‖₂` for `f ∈ E_L`. -/
theorem proposition34 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ spectralSpace I M L, ∀ z : M,
      gradNorm I f z ≤ C * √(finrank ℝ (spectralSpace I M L)) * √L * √(∫ x, f x ^ 2 ∂V) := by
  sorry

variable (I M) in
omit [Nonempty M] in
/-- **Corollary 3.3** (Bernstein's inequality): `‖∇u‖_∞ ≤ C √l ‖u‖_∞` if `Δ u = -l u`. -/
theorem corollary33 : ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (l : ℝ), ContMDiff I 𝓘(ℝ) ∞ u → 0 ≤ l →
    (∀ x, BL.laplacian I u x = -l * u x) → ∀ B : ℝ, (∀ x, |u x| ≤ B) →
      ∀ x, gradNorm I u x ≤ C * √l * B := by
  sorry

variable (I M) in
/-- `‖∇f‖_∞ ≤ C √L ‖f‖_∞` for `f ∈ E_L`: the inequality that the paper states as a conjecture. -/
theorem bernstein_sup (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ spectralSpace I M L, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x, gradNorm I f x ≤ C * √L * B := by
  sorry

/-- **Proposition 5.7.** Functions of `E_L` concentrated in the ball `B(ξ, R₀/√L)`. -/
theorem proposition57 (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ C₁ : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ ∀ (ξ : M) (L : ℝ), 1 ≤ L → ∃ f ∈ spectralSpace I M L,
      ∫ x, f x ^ 2 ∂V = 1 ∧ ∫ x in (Metric.ball ξ (R₀ / √L))ᶜ, f x ^ 2 ∂V < ε ∧
      ∀ A : Set M, MeasurableSet A → ∫ x in A, f x ^ 2 ∂V ≤
        C₁ * (V.real (A ∩ Metric.ball ξ (R₀ / √L)) / V.real (Metric.ball ξ (R₀ / √L))) + ε := by
  sorry

/-- **Section 2, (3)**, with the error `o(L^{m/2})`:
`dim E_L = vol(M) σ_m (2π)^{-m} L^{m/2} + o(L^{m/2})`. -/
theorem tendsto_finrank (hm : 1 ≤ finrank ℝ E) (hV : BL.IsVolume I V) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (spectralSpace I M L) : ℝ) / √L ^ finrank ℝ E) atTop
      (𝓝 (V.real Set.univ * weylConstant (finrank ℝ E))) := by
  sorry

/-- The zeros of a function of `E_L`, `f ≠ 0`, are a null set. The paper does not state it, but it
is necessary for Theorem 1.1 when `L` is bounded. -/
theorem measure_zeros (hV : BL.IsVolume I V) {L : ℝ} (hL : 0 ≤ L) {f : M → ℝ}
    (hf : f ∈ spectralSpace I M L) (hf0 : f ≠ 0) : V {x | f x = 0} = 0 := by
  sorry

end Final

end CLS
