/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import CarlesonLS.BL.Manifold.Localized

/-!
# The harmonic extension (Section 3)

For a finite combination `f = ∑ a_i φ_i` of eigenfunctions `Δ φ_i = -s_i² φ_i` the function
`h(z, t) = ∑ a_i φ_i(z) e^{s_i t}` is harmonic in `M × ℝ` and `h(z, 0) = f(z)`. Proposition 3.1
compares the norms of `f` and `h`.

The frequency `s_i` is the square root of the eigenvalue. In this file and in the next ones the
bound of the frequencies is `Λ = √L`, so that `S.E Λ` is the space `E_L` of the paper.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

section System

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {μ : Measure M}

/-- The function `h(z, t) = ∑_{i ∈ F} a_i φ_i(z) e^{s_i t}`. The first argument is `t`. -/
noncomputable def ext (S : BL.SpectralSystem M μ) (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) (z : M) :
    ℝ :=
  ∑ i ∈ F, a i * Real.exp (S.lam i * t) * S.φ i z

/-- The harmonic extension of `f ∈ E_L`, `Λ = √L`. -/
noncomputable def harmonicExt (S : BL.SpectralSystem M μ) (Λ : ℝ) (f : M → ℝ) : ℝ → M → ℝ :=
  ext S (S.idx Λ) (S.coef f)

variable (S : BL.SpectralSystem M μ)

/-- `h(z, 0) = f(z)`. -/
theorem harmonicExt_zero [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] {Λ : ℝ}
    {f : M → ℝ} (hf : f ∈ S.E Λ) (z : M) : harmonicExt S Λ f 0 z = f z := by
  sorry

/-- The extension is continuous on `ℝ × M`. -/
theorem continuous_ext (F : Finset S.ι) (a : S.ι → ℝ) :
    Continuous fun p : ℝ × M ↦ ext S F a p.1 p.2 := by
  sorry

/-- `∂h/∂t` is a function of the same form, with coefficients `s_i a_i`. -/
theorem hasDerivAt_ext (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) (z : M) :
    HasDerivAt (fun t ↦ ext S F a t z) (ext S F (fun i ↦ S.lam i * a i) t z) t := by
  sorry

/-- **Proposition 3.1**, (3.2):
`2r e^{-2r} ‖f‖² ≤ √L ‖h‖²_{L²(M × I_r)} ≤ 2r e^{2r} ‖f‖²`, `I_r = (-r/√L, r/√L)`. -/
theorem proposition31 [CompactSpace M] [OpensMeasurableSpace M] [IsFiniteMeasure μ] {Λ r : ℝ}
    (hΛ : 0 < Λ) (hr : 0 < r) {f : M → ℝ} (hf : f ∈ S.E Λ) :
    2 * r * Real.exp (-2 * r) * ∫ x, f x ^ 2 ∂μ ≤
      Λ * ∫ t in Set.Ioo (-(r / Λ)) (r / Λ), ∫ x, harmonicExt S Λ f t x ^ 2 ∂μ ∧
    Λ * ∫ t in Set.Ioo (-(r / Λ)) (r / Λ), ∫ x, harmonicExt S Λ f t x ^ 2 ∂μ ≤
      2 * r * Real.exp (2 * r) * ∫ x, f x ^ 2 ∂μ := by
  sorry

end System

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The extension is smooth on `M` for each `t`. -/
theorem contMDiff_ext (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (ext S F a t) := by
  sorry

/-- The extension is harmonic: `Δ_M h + ∂²h/∂t² = 0` (use `hasDerivAt_ext` twice). -/
theorem laplaceBeltrami_ext (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ) (t : ℝ) (z : M) :
    laplaceBeltrami I (ext S F a t) z = -ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z := by
  sorry

end CLS
