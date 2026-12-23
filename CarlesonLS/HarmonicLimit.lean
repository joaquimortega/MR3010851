/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Limits of harmonic functions for rescaled metrics (Lemma 5.9 and Remark 5.10)

If `H_n` is harmonic for a metric `g_n` on an open set of `ℝ^d`, the metrics and their first
derivatives converge to those of the Euclidean metric, and `H_n → H` locally uniformly, then `H` is
harmonic. The proof is the one of the paper: `H` is weakly harmonic, and Weyl's lemma.
-/

@[expose] public section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology

namespace CLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `∑_i ∂_i (∑_j A_{ij} ∂_j u)` for a matrix of functions `A`. -/
noncomputable def divForm (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, fderiv ℝ (fun y ↦ ∑ j, A y i j * fderiv ℝ u y (EuclideanSpace.single j 1)) x
    (EuclideanSpace.single i 1)

/-- The Laplacian of the metric `g` in the coordinates of `ℝ^d`:
`Δ_g u = |g|^{-1/2} ∑ ∂_i (|g|^{1/2} g^{ij} ∂_j u)`. -/
noncomputable def metricLaplacian (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (√(g x).det)⁻¹ * divForm (fun y ↦ √(g y).det • (g y)⁻¹) u x

/-- **Remark 5.10**, in weak form. Let `A^n → A₀` and `H_n → H` locally uniformly, `A^n` with its
first derivatives, with `∑ ∂_i (A^n_{ij} ∂_j H_n) = 0`. Then `H` is a weak solution of the equation of the
limit matrix `A₀`. -/
theorem integral_mul_divForm_transpose_eq_zero_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {A : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {A₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G : ℕ → EuclideanSpace ℝ ι → ℝ}
    {G₀ : EuclideanSpace ℝ ι → ℝ}
    (hA : ∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A n x i j) Ω)
    (hA₀ : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A₀ x i j) Ω)
    (hA0 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ A n x i j) (fun x ↦ A₀ x i j) atTop Ω)
    (hA1 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fun y ↦ A n y i j) x)
      (fun x ↦ fderiv ℝ (fun y ↦ A₀ y i j) x) atTop Ω)
    (hG : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (G n) Ω)
    (hdiv : ∀ᶠ n in atTop, ∀ x ∈ Ω, divForm (A n) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop Ω) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x, G₀ x * divForm (fun y ↦ (A₀ y).transpose) φ x = 0 := by
  sorry

/-- The limit of solutions of `∑ ∂_i (A^n_{ij} ∂_j H_n) = 0` is harmonic if `A^n → 1` with its first
derivatives, locally uniformly. This is the case of Remark 5.10 that is used in the proof of
Proposition 5.11: the limit metric is Euclidean, the metrics are not rescalings of one metric. -/
theorem harmonicOnNhd_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {A : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {G : ℕ → EuclideanSpace ℝ ι → ℝ}
    {G₀ : EuclideanSpace ℝ ι → ℝ}
    (hA : ∀ᶠ n in atTop, ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A n x i j) Ω)
    (hA0 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ A n x i j)
      (fun _ ↦ (1 : Matrix ι ι ℝ) i j) atTop Ω)
    (hA1 : ∀ i j, TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fun y ↦ A n y i j) x)
      (fun _ ↦ 0) atTop Ω)
    (hG : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (G n) Ω)
    (hdiv : ∀ᶠ n in atTop, ∀ x ∈ Ω, divForm (A n) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop Ω) :
    HarmonicOnNhd G₀ Ω := by
  sorry

/-- **Lemma 5.9.** Let `g` be a smooth metric on the ball `B(0, ρ)` of `ℝ^d` with `g(0) = 1`, let
`L_n → ∞` and `g_n(z) = g(z / L_n)`. If `H_n` is harmonic for `g_n` in the ball and `H_n → H`
uniformly on compact subsets, then `H` is harmonic in the Euclidean sense. -/
theorem lemma59 {ρ : ℝ} {g : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ g x i j) (Metric.ball 0 ρ))
    (hpos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ, (g x).PosDef) (hg0 : g 0 = 1)
    {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) {G : ℕ → EuclideanSpace ℝ ι → ℝ}
    {G₀ : EuclideanSpace ℝ ι → ℝ} (hG : ∀ n, ContDiffOn ℝ 2 (G n) (Metric.ball 0 ρ))
    (hharm : ∀ n, 1 ≤ l n → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ,
      metricLaplacian (fun y ↦ g ((l n)⁻¹ • y)) (G n) x = 0)
    (hlim : TendstoLocallyUniformlyOn G G₀ atTop (Metric.ball 0 ρ)) :
    HarmonicOnNhd G₀ (Metric.ball 0 ρ) := by
  sorry

end CLS
