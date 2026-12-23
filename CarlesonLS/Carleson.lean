/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.SubMean

/-!
# Characterization of the Carleson measures (Section 4)

Lemma 4.4, Theorem 4.2 (= Theorem 1.2), Theorem 4.6 (Plancherel–Pólya) and Remark 4.7, for the
spaces `E_L = S.E (√L)`.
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
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The geometric condition (4.1), with balls of radius `c / √L`:
`μ_L(B(ξ, c/√L)) ≤ C / k_L`. -/
def BallCondition {M : Type*} [MetricSpace M] [MeasurableSpace M] (E : ℝ → Submodule ℝ (M → ℝ))
    (μ : ℝ → Measure M) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ξ : M,
    μ L (Metric.ball ξ (c / √L)) ≤ ENNReal.ofReal (C / finrank ℝ (E L))

/-- **Lemma 4.4.** In (4.1) the radius `1/√L` can be replaced by `c/√L`, `0 < c < 1`. -/
theorem lemma44 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    BallCondition (fun L ↦ S.E (√L)) μ 1 ↔ BallCondition (fun L ↦ S.E (√L)) μ c := by
  sorry

/-- **Theorem 4.2.** The sequence `μ` is Carleson if and only if `μ_L(B(ξ, 1/√L)) ≤ C / k_L`. -/
theorem theorem42 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) :
    IsCarleson (riemannianVolume I M) (fun L ↦ S.E (√L)) μ ↔
      BallCondition (fun L ↦ S.E (√L)) μ 1 := by
  sorry

/-- **Remark 4.3**: condition (4.1) in terms of the volume of the balls. -/
theorem remark43 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) :
    BallCondition (fun L ↦ S.E (√L)) μ 1 ↔
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ξ : M, μ L (Metric.ball ξ (1 / √L)) ≤
        ENNReal.ofReal C * riemannianVolume I M (Metric.ball ξ (1 / √L)) := by
  sorry

/-- **Theorem 4.6 (Plancherel–Pólya).** `Z` is a finite union of uniformly separated families if and
only if `(1/k_L) ∑ |f(z_{Lj})|² ≤ C ∫ |f|²` for `f ∈ E_L`. -/
theorem theorem46 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (Z : BL.TriangularFamily M) :
    (∃ N : ℕ, IsFiniteUnionSeparated N Z) ↔
      BL.PlancherelPolya (riemannianVolume I M) (fun L ↦ S.E (√L)) Z := by
  sorry

/-- **Remark 4.7.** With the normalized kernels `K̃_L(·, z) = K_L(·, z) / ‖K_L(·, z)‖`, (4.2) says
that they are a Bessel sequence: `∑ |⟨f, K̃_L(·, z_{Lj})⟩|² ≤ C ‖f‖²`. -/
theorem remark47 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (Z : BL.TriangularFamily M) :
    BL.PlancherelPolya (riemannianVolume I M) (fun L ↦ S.E (√L)) Z ↔
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E (√L),
        ∑ j, (∫ x, f x * (S.K (√L) (Z.pt L j) x /
          √(∫ y, S.K (√L) (Z.pt L j) y ^ 2 ∂riemannianVolume I M)) ∂riemannianVolume I M) ^ 2 ≤
          C * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  sorry

end CLS
