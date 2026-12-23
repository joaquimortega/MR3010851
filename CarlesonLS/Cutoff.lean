/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BL.Manifold.HeatModel

/-!
# Cut-off functions on small balls, with uniform bounds

They are used in the gradient estimate for harmonic functions. The bounds of the gradient and of the
Laplacian do not depend on the centre of the ball.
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

/-- A cut-off function of the ball `B(z, r)`: it is `1` on `B(z, κ r)`, vanishes outside `B(z, r)`,
and its gradient and Laplacian are bounded by `C / r` and `C / r²`. -/
structure IsCutoffAt (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C κ : ℝ) (z : M) (r : ℝ) (η : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ η
  nonneg : ∀ w, 0 ≤ η w
  le_one : ∀ w, η w ≤ 1
  eq_one : ∀ w, dist z w ≤ κ * r → η w = 1
  eq_zero : ∀ w, r ≤ dist z w → η w = 0
  norm_mgradient_le : ∀ w, ‖mgradient I η w‖ ≤ C / r
  abs_laplaceBeltrami_le : ∀ w, |laplaceBeltrami I η w| ≤ C / r ^ 2

variable (I M) in
/-- Cut-off functions exist for all the balls of radius at most `1`, with the same constants. -/
theorem exists_isCutoffAt : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ < 1 ∧ ∀ (z : M) (r : ℝ), 0 < r → r ≤ 1 →
    ∃ η : M → ℝ, IsCutoffAt I C κ z r η := by
  sorry

end CLS
