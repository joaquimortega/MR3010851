/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.AdaptedChart
public import CarlesonLS.SubMean

/-!
# The local estimate (5.4)

This is the main step of Proposition 5.11, by compactness: if (5.4) fails, suitable rescalings of
the harmonic extensions converge to a harmonic function in a ball of `ℝ^{m+1}` which vanishes on a
set of positive measure of `ℝ^m`, but not at the origin.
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

/-- The set `D = D_{ε, ρ, f}` of the proof of Proposition 5.11:
`|f(z)|² ≥ ε ⨍_{B(z, ρ) × (-ρ, ρ)} |h|²`, where `h` is the harmonic extension of `f`. -/
def goodSet (S : BL.SpectralSystem M (riemannianVolume I M)) (Λ ε ρ : ℝ) (f : M → ℝ) : Set M :=
  {z | ε * ((2 * ρ * (riemannianVolume I M).real (Metric.ball z ρ))⁻¹ *
    ∫ s in Set.Ioo (-ρ) ρ, ∫ w in Metric.ball z ρ, harmonicExt S Λ f s w ^ 2
      ∂riemannianVolume I M) ≤ f z ^ 2}

/-- **The estimate (5.4)** for `L` large: if `A` has density at least `δ` in `B(w, r/√L)`, then
`|f(w)|² ≤ C / vol(B(w, r/√L)) ∫_{A ∩ B(w, r/√L)} |f|²` for `w ∈ D`. Here `D` is defined with the
radius `64 r/√L`, larger than the radius of the density of `A`. -/
theorem exists_local_estimate (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r ε δ : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Λ₀ C : ℝ, 1 ≤ Λ₀ ∧ 0 < C ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ f ∈ S.E Λ, ∀ A : Set M, MeasurableSet A →
      ∀ w ∈ goodSet S Λ ε (64 * r / Λ) f,
        δ * (riemannianVolume I M).real (Metric.ball w (r / Λ)) ≤
          (riemannianVolume I M).real (A ∩ Metric.ball w (r / Λ)) →
        f w ^ 2 ≤ C / (riemannianVolume I M).real (Metric.ball w (r / Λ)) *
          ∫ x in A ∩ Metric.ball w (r / Λ), f x ^ 2 ∂riemannianVolume I M := by
  sorry

end CLS
