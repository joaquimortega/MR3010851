/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import CarlesonLS.BL.Manifold.Localized

/-!
# The Riesz kernels and Proposition 5.7

The Riesz kernel of index `N` is `S_L^N(z, ξ) = ∑ (1 - λ_i/L)^N φ_i(z) φ_i(ξ)`. The paper quotes the
estimate (5.1), with the decay `(1 + √L d(z, ξ))^{-(N+1)}`. Here it is proved with a smaller
exponent `j`, `j + 4 ≤ N`; this is enough, because `N` is chosen large. With them we construct
functions of `E_L` that are concentrated in a ball of radius `R₀/√L`, and prove that the
Logvinenko–Sereda sequences are relatively dense (Proposition 5.8).
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty


/-- The multiplier `(1 - x²)_+^N` of the Riesz kernel, as a function of the frequency `x`. -/
noncomputable def rieszMultiplier (N : ℕ) (x : ℝ) : ℝ := max (1 - x ^ 2) 0 ^ N

/-- The Riesz multiplier has a Fourier representation with tails of order `T^{-j}`, `j + 4 ≤ N`. -/
theorem hasFourierTail_rieszMultiplier {N j : ℕ} (h : j + 4 ≤ N) :
    BL.HasFourierTail (rieszMultiplier N) j := by
  sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The Riesz kernel `S_L^N(z, ξ)`, `Λ = √L`. -/
noncomputable def rieszKernel (S : BL.SpectralSystem M (riemannianVolume I M)) (N : ℕ) (Λ : ℝ)
    (z ξ : M) : ℝ :=
  S.kernel (rieszMultiplier N) Λ z ξ

/-- The Riesz kernel is `∑ (1 - λ_i/L)^N φ_i(z) φ_i(ξ)`, with `λ_i = s_i²` and `L = Λ²`. -/
theorem rieszKernel_eq (S : BL.SpectralSystem M (riemannianVolume I M)) (N : ℕ) {Λ : ℝ}
    (hΛ : 0 < Λ) (z ξ : M) :
    rieszKernel S N Λ z ξ =
      ∑ i ∈ S.idx Λ, (1 - S.lam i ^ 2 / Λ ^ 2) ^ N * S.φ i z * S.φ i ξ := by
  sorry

/-- The estimate (5.1) with a smaller exponent. -/
theorem exists_abs_rieszKernel_le (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {N j : ℕ}
    (hN : j + 4 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ z ξ : M,
      |rieszKernel S N Λ z ξ| ≤ C * Λ ^ finrank ℝ E / (1 + Λ * dist z ξ) ^ j := by
  sorry

/-- `c L^{m/2} ≤ ‖S_L^N(·, ξ)‖² ≤ C L^{m/2}`. -/
theorem exists_integral_rieszKernel_sq_bounds (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ ξ : M,
      c * Λ ^ finrank ℝ E ≤ ∫ z, rieszKernel S N Λ z ξ ^ 2 ∂riemannianVolume I M ∧
      ∫ z, rieszKernel S N Λ z ξ ^ 2 ∂riemannianVolume I M ≤ C * Λ ^ finrank ℝ E := by
  sorry

/-- **Proposition 5.7.** For `ε > 0` there are `R₀` and `C₁` such that for all `ξ ∈ M` and `L ≥ 1`
there is `f ∈ E_L` with `‖f‖₂ = 1`, `∫_{M ∖ B(ξ, R₀/√L)} |f|² < ε`, and, for every measurable `A`,
`∫_A |f|² ≤ C₁ vol(A ∩ B(ξ, R₀/√L)) / vol(B(ξ, R₀/√L)) + ε`. The constants do not depend on `ξ`, `L`
and `f`. -/
theorem proposition57 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ C₁ : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ ∀ (ξ : M) (Λ : ℝ), 1 ≤ Λ → ∃ f ∈ S.E Λ,
      ∫ x, f x ^ 2 ∂riemannianVolume I M = 1 ∧
      ∫ x in (Metric.ball ξ (R₀ / Λ))ᶜ, f x ^ 2 ∂riemannianVolume I M < ε ∧
      ∀ A : Set M, MeasurableSet A → ∫ x in A, f x ^ 2 ∂riemannianVolume I M ≤
        C₁ * ((riemannianVolume I M).real (A ∩ Metric.ball ξ (R₀ / Λ)) /
          (riemannianVolume I M).real (Metric.ball ξ (R₀ / Λ))) + ε := by
  sorry

/-- **Proposition 5.8.** A Logvinenko–Sereda sequence is relatively dense. -/
theorem proposition58 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L))
    (hLS : IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A) :
    IsRelativelyDense (riemannianVolume I M) A := by
  sorry

end CLS
