/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Carleson
public import CarlesonLS.Sufficiency

/-!
# Remarks and examples

* The asymptotics of the kernel in Section 2, with the error `o(L^{m/2})`.
* Remark 5.5, which needs a further hypothesis for the small values of `L`, and Theorem 5.6 for
  sequences indexed by a subset of `[1, ∞)`.
* The example after Remark 5.5 (complements of small balls around separated points).
* Remark 5.12 (the circle).
* The theorems for functions with complex values.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Circle

/-- The length of the circle is positive. -/
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The lower half of the circle, `A = {Im z < 0}`, in the variable `θ`, `z = e^{iθ}`. -/
def lowerHalfCircle : Set (AddCircle (2 * Real.pi)) :=
  {θ | (AddCircle.toCircle θ : ℂ).im < 0}

/-- **Remark 5.12**, first part: for `p(z) = a z^n + b z̄^n` on the circle,
`∫ |p|^q = 2 ∫_{A} |p|^q`, where `A` is the lower half circle. The paper has `q = 1` and `q = 2`. -/
theorem remark512_integral (n q : ℕ) (a b : ℂ) :
    ∫ θ : AddCircle (2 * Real.pi), ‖a * (AddCircle.toCircle θ : ℂ) ^ n +
        b * (starRingEnd ℂ (AddCircle.toCircle θ : ℂ)) ^ n‖ ^ q =
      2 * ∫ θ in lowerHalfCircle, ‖a * (AddCircle.toCircle θ : ℂ) ^ n +
        b * (starRingEnd ℂ (AddCircle.toCircle θ : ℂ)) ^ n‖ ^ q := by
  sorry

/-- **Remark 5.12**, second part: the sequence `A_L = A` is not relatively dense. -/
theorem remark512_not_isRelativelyDense :
    ¬ IsRelativelyDense (volume : Measure (AddCircle (2 * Real.pi))) fun _ ↦ lowerHalfCircle := by
  sorry

end Circle

section Complex

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {V : Measure M} [IsFiniteMeasure V] {E : ℝ → Submodule ℝ (M → ℝ)}

/-- The Logvinenko–Sereda inequality for the functions `u + iv`, `u, v ∈ E_L`. -/
theorem IsLogvinenkoSereda.complex (hE : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L, Continuous f) {A : ℝ → Set M}
    (h : IsLogvinenkoSereda V E A) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u ∈ E L, ∀ v ∈ E L,
      ∫ x, ‖(u x + v x * Complex.I : ℂ)‖ ^ 2 ∂V ≤
        C * ∫ x in A L, ‖(u x + v x * Complex.I : ℂ)‖ ^ 2 ∂V := by
  sorry

/-- The Carleson inequality for the functions `u + iv`, `u, v ∈ E_L`. -/
theorem IsCarleson.complex (hE : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L, Continuous f) {μ : ℝ → Measure M}
    (h : IsCarleson V E μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u ∈ E L, ∀ v ∈ E L,
      ∫⁻ x, ENNReal.ofReal (‖(u x + v x * Complex.I : ℂ)‖ ^ 2) ∂μ L ≤
        ENNReal.ofReal (C * ∫ x, ‖(u x + v x * Complex.I : ℂ)‖ ^ 2 ∂V) := by
  sorry

end Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The constant `σ_m / (2π)^m` of Section 2, `σ_m = 2 π^{m/2} / (m Γ(m/2))`. -/
noncomputable def weylConstant (m : ℕ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) / (m * Real.Gamma ((m : ℝ) / 2)) / (2 * Real.pi) ^ m

/-- **Section 2, (2)**, with the error `o(L^{m/2})`:
`K_L(z, z) = σ_m (2π)^{-m} L^{m/2} + o(L^{m/2})` uniformly in `z`. -/
theorem kernel_diag_asymptotic (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
      |S.K (√L) z z - weylConstant (finrank ℝ E) * √L ^ finrank ℝ E| ≤ η * √L ^ finrank ℝ E := by
  sorry

/-- **Section 2, (3)**, with the error `o(L^{m/2})`:
`k_L = vol(M) σ_m (2π)^{-m} L^{m/2} + o(L^{m/2})`. -/
theorem tendsto_finrank (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (S.E (√L)) : ℝ) / √L ^ finrank ℝ E) atTop
      (𝓝 ((riemannianVolume I M).real Set.univ * weylConstant (finrank ℝ E))) := by
  sorry

/-- **Remark 5.5**, corrected. A sequence is relatively dense if and only if it satisfies the
condition for `L ≥ L₀` and the sets `A_L`, `1 ≤ L < L₀`, have measure bounded below. -/
theorem remark55 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    {L₀ : ℝ} (hL₀ : 1 ≤ L₀) :
    IsRelativelyDense (riemannianVolume I M) A ↔
      (∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
        ρ ≤ (riemannianVolume I M).real (A L ∩ Metric.ball z (r / √L)) /
          (riemannianVolume I M).real (Metric.ball z (r / √L))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 1 ≤ L → L < L₀ → δ ≤ (riemannianVolume I M).real (A L) := by
  sorry

/-- **Theorem 5.6** for the values of `L` in a set `T ⊆ [1, ∞)`, for example the integers or
`[L₀, ∞)`. -/
theorem theorem56_on (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {T : Set ℝ} (hT : ∀ L ∈ T, 1 ≤ L)
    {A : ℝ → Set M} (hA : ∀ L, MeasurableSet (A L)) :
    (∃ C : ℝ, 0 < C ∧ ∀ L ∈ T, ∀ f ∈ S.E (√L), ∫ x, f x ^ 2 ∂riemannianVolume I M ≤
        C * ∫ x in A L, f x ^ 2 ∂riemannianVolume I M) ↔
      ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ L ∈ T, ∀ z : M,
        ρ ≤ (riemannianVolume I M).real (A L ∩ Metric.ball z (r / √L)) /
          (riemannianVolume I M).real (Metric.ball z (r / √L)) := by
  sorry

/-- The example after Remark 5.5: the complement of the balls `B(z_{Lj}, s / (10 √L))`, where `s` is
the separation constant of the family, is relatively dense. The condition `s ≤ diam M` is necessary
only if for some `L` there is one point. (Then `s` can be so large that `A_L` is empty.) -/
theorem isRelativelyDense_compl_balls (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {s : ℝ}
    (hs : 0 < s) (hsd : s ≤ Metric.diam (Set.univ : Set M)) {Z : BL.TriangularFamily M}
    (hZ : ∀ L : ℝ, 1 ≤ L → ∀ j k, j ≠ k → s / √L ≤ dist (Z.pt L j) (Z.pt L k)) :
    IsRelativelyDense (riemannianVolume I M)
      fun L ↦ (⋃ j, Metric.ball (Z.pt L j) (s / (10 * √L)))ᶜ := by
  sorry

end CLS
