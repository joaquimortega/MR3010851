/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.GradientEstimate
public import CarlesonLS.BL.PlancherelPolya

/-!
# The submean value inequality (3.1) and the Bernstein inequalities of Section 3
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
  [MeasurableSpace M] [BorelSpace M] {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- **The submean value inequality** for `|h|²` on the cylinder of centre `(z, t)` and radius
`ρ ≤ 1`, with a constant that depends only on `M`. -/
theorem exists_sq_ext_le [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      ext S F a t z ^ 2 ≤ C / ρ ^ (finrank ℝ E + 1) *
        ∫ s in Set.Ioo (t - ρ) (t + ρ), ∫ w in Metric.ball z ρ, ext S F a s w ^ 2
          ∂riemannianVolume I M := by
  sorry

/-- **(3.1)**: `|f(z)|² ≤ C_r L^{(m+1)/2} ∫_{B(z, r/√L) × I_r} |h|²`, with `Λ = √L`. -/
theorem exists_sq_le_cylinder [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ}
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      f z ^ 2 ≤ C * Λ ^ (finrank ℝ E + 1) *
        ∫ s in Set.Ioo (-(r / Λ)) (r / Λ), ∫ w in Metric.ball z (r / Λ), harmonicExt S Λ f s w ^ 2
          ∂riemannianVolume I M := by
  sorry

/-- **Lemma 3.5**: `|∇f(z)|² ≤ C_r L^{(m+3)/2} ∫_{B(z, r/√L) × I_r} |h|²`. -/
theorem lemma35 [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      ‖mgradient I f z‖ ^ 2 ≤ C * Λ ^ (finrank ℝ E + 3) *
        ∫ s in Set.Ioo (-(r / Λ)) (r / Λ), ∫ w in Metric.ball z (r / Λ), harmonicExt S Λ f s w ^ 2
          ∂riemannianVolume I M := by
  sorry

/-- **Proposition 3.4**: `‖∇f‖_∞ ≤ C √k_L √L ‖f‖₂`. -/
theorem proposition34 [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      ‖mgradient I f z‖ ≤ C * √(finrank ℝ (S.E Λ)) * Λ *
        √(∫ x, f x ^ 2 ∂riemannianVolume I M) := by
  sorry

/-- **Corollary 3.3** (Bernstein's inequality for an eigenfunction): `‖∇u‖_∞ ≤ C √l ‖u‖_∞` if
`Δ u = -l u`. -/
theorem corollary33 [Nonempty M] (h : S.IsLaplace I) : ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (l : ℝ),
    ContMDiff I 𝓘(ℝ) ∞ u → 0 ≤ l → (∀ x, laplaceBeltrami I u x = -l * u x) →
      ∀ B : ℝ, (∀ x, |u x| ≤ B) → ∀ x, ‖mgradient I u x‖ ≤ C * √l * B := by
  sorry

/-- The inequality `‖∇f‖_∞ ≤ C √L ‖f‖_∞` for `f ∈ E_L`, which the paper states as a conjecture. -/
theorem exists_bernstein_sup [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x, ‖mgradient I f x‖ ≤ C * Λ * B := by
  sorry

/-- The `L²` Bernstein inequality: `‖∇f‖₂ ≤ √L ‖f‖₂` for `f ∈ E_L`. -/
theorem integral_norm_mgradient_sq_le (h : S.IsLaplace I) {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : M → ℝ}
    (hf : f ∈ S.E Λ) :
    ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M ≤
      Λ ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  sorry

end CLS
