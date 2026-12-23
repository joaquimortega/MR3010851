/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Cutoff
public import CarlesonLS.Extension

/-!
# The gradient estimate for harmonic functions (the theorem of Schoen and Yau, (3.3))

The paper quotes the theorem of Schoen and Yau for harmonic functions on a ball of a complete
manifold with Ricci curvature bounded below. It is applied to the harmonic extensions, in `M × ℝ`
(Remark 3.2). Here this case is proved, for the cylinders `B(z, ρ) × (t - ρ, t + ρ)`, by the method
of Bernstein: Bochner's formula and the maximum principle for `η² |∇h|² + A h²`.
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
  [MeasurableSpace M] [BorelSpace M]

/-- `|∇_N h|² = |∇_M h|² + (∂h/∂t)²` at the point `(z, t)`, for `h = ext S F a`. -/
noncomputable def energy (S : BL.SpectralSystem M (riemannianVolume I M)) (F : Finset S.ι)
    (a : S.ι → ℝ) (t : ℝ) (z : M) : ℝ :=
  ‖mgradient I (ext S F a t) z‖ ^ 2 + ext S F (fun i ↦ S.lam i * a i) t z ^ 2

variable {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- **The gradient estimate (3.3)** for the harmonic extension, on the cylinder of centre `(z, t)`
and radius `ρ`: `|∇_N h(z, t)| ≤ C ((1 + ρ) / ρ) sup |h|`. The constant depends only on `M`. -/
theorem exists_energy_le (h : S.IsLaplace I) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ B : ℝ), 0 < ρ →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      energy S F a t z ≤ (C * ((1 + ρ) / ρ) * B) ^ 2 := by
  sorry

/-- The corresponding Lipschitz estimate near the centre of a cylinder of radius `ρ ≤ 1`. -/
theorem exists_abs_ext_sub_le (h : S.IsLaplace I) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ < 1 ∧
    ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ B : ℝ), 0 < ρ → ρ ≤ 1 →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      ∀ w s, dist z w ≤ κ * ρ → |s - t| ≤ κ * ρ →
        |ext S F a s w - ext S F a t z| ≤ C / ρ * (dist z w + |s - t|) * B := by
  sorry

end CLS
