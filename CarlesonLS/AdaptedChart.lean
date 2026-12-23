/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.UniqueContinuation
public import CarlesonLS.BL.Manifold.Localized

/-!
# Coordinates adapted to a point

At each point `p` of `M` there are coordinates `Θ`, defined on a ball of `ℝ^m`, with `Θ(0) = p`, in
which the metric at `p` is the Euclidean one and distances are distorted at most by a factor `2`.
They replace the exponential map of the paper: in the proof of Proposition 5.11 the centres `w_n`
vary, and one chart around their limit is used for all of them.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Coordinates `Θ` around `p`, defined on the ball `B(0, R)` of `ℝ^m`. `J` is the density of the
volume and `A = J g^{-1}` the matrix of the Laplacian in divergence form. -/
structure AdaptedChart (p : M) where
  /-- The parametrization. -/
  Θ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M
  /-- The radius of the ball in which it is defined. -/
  R : ℝ
  /-- The density of the volume. -/
  J : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ
  /-- The matrix `J g^{ij}`. -/
  A : EuclideanSpace ℝ (Fin (finrank ℝ E)) → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ
  R_pos : 0 < R
  map_zero : Θ 0 = p
  contDiffOn_comp : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ContDiffOn ℝ ∞ (u ∘ Θ) (Metric.ball 0 R)
  dist_le : ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R, dist (Θ x) (Θ y) ≤ 2 * ‖x - y‖
  le_dist : ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R, ‖x - y‖ ≤ 2 * dist (Θ x) (Θ y)
  ball_subset : Metric.ball p (R / 2) ⊆ Θ '' Metric.ball 0 R
  measure_image : ∀ s ⊆ Metric.ball 0 R, MeasurableSet s →
    riemannianVolume I M (Θ '' s) = ∫⁻ x in s, ENNReal.ofReal (J x)
  contDiffOn_J : ContDiffOn ℝ ∞ J (Metric.ball 0 R)
  J_pos : ∀ x ∈ Metric.ball 0 R, 0 < J x
  J_zero : J 0 = 1
  contDiffOn_A : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) (Metric.ball 0 R)
  isSymm_A : ∀ x ∈ Metric.ball 0 R, (A x).IsSymm
  A_zero : A 0 = 1
  divForm_comp : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ∀ x ∈ Metric.ball 0 R,
    divForm A (u ∘ Θ) x = J x * laplaceBeltrami I u (Θ x)

/-- Adapted coordinates exist at each point. -/
theorem nonempty_adaptedChart [IsRiemannianManifold I M] (p : M) : Nonempty (AdaptedChart I p) := by
  sorry

variable {I} [IsRiemannianManifold I M] [Nonempty M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The zero set of a function of `E_L`, `f ≠ 0`, is a null set. -/
theorem volume_zeros_of_mem (h : S.IsLaplace I) {Λ : ℝ} {f : M → ℝ} (hf : f ∈ S.E Λ)
    (hf0 : f ≠ 0) : riemannianVolume I M {x | f x = 0} = 0 := by
  sorry

end CLS
