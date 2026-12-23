/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BlowUp
public import CarlesonLS.Necessity

/-!
# Relatively dense sequences are Logvinenko–Sereda (Proposition 5.11 and Theorem 5.6)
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

/-- The norm of `f` is almost concentrated on `D`. -/
theorem exists_setIntegral_compl_goodSet_le (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ,
      ∫ x in (goodSet S Λ ε (r / Λ) f)ᶜ, f x ^ 2 ∂riemannianVolume I M ≤
        C * ε * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  sorry

/-- The inequality of Proposition 5.11 for bounded `L`: sets of measure at least `δ` control the
norm in the finite dimensional space `E_{L₀}`. -/
theorem exists_integral_le_of_measure_ge (h : S.IsLaplace I) (Λ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ S.E Λ₀, ∀ A : Set M, MeasurableSet A →
      δ ≤ (riemannianVolume I M).real A →
        ∫ x, f x ^ 2 ∂riemannianVolume I M ≤ C * ∫ x in A, f x ^ 2 ∂riemannianVolume I M := by
  sorry

/-- **Proposition 5.11.** A relatively dense sequence is Logvinenko–Sereda. -/
theorem proposition511 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L)) (hd : IsRelativelyDense (riemannianVolume I M) A) :
    IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A := by
  sorry

/-- **Theorem 5.6 (= Theorem 1.1).** -/
theorem theorem56 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L)) :
    IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A ↔
      IsRelativelyDense (riemannianVolume I M) A :=
  ⟨proposition58 h hm hA, proposition511 h hm hA⟩

end CLS
