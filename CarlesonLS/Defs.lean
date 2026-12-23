/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BL.Coordinates

/-!
# Definitions of the paper

Carleson sequences, Logvinenko–Sereda sequences, relatively dense sequences, for a family of spaces
of functions `E : ℝ → Submodule ℝ (M → ℝ)` on a metric measure space `(M, V)`. In the paper `M` is a
compact Riemannian manifold, `V` its volume and `E L` the span of the eigenfunctions of the
Laplacian with eigenvalue `-l`, `0 ≤ l ≤ L`: this is `CLS.spectralSpace`. The Laplacian and the
volume are written in coordinates in `CarlesonLS.BL.Coordinates`.

The numbers are those of the paper (Forum Math. 25 (2013), 151–172).
-/

@[expose] public section

open MeasureTheory Module Bundle
open scoped ContDiff ENNReal Manifold

namespace CLS

section Metric

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- **Definition 4.1.** The sequence of measures `μ` is `L²`-Carleson:
`∫ |f|² dμ_L ≤ C ∫ |f|² dV` for all `L ≥ 1` and `f ∈ E_L`, with `C` independent of `L` and `f`. -/
def IsCarleson (V : Measure M) (E : ℝ → Submodule ℝ (M → ℝ)) (μ : ℝ → Measure M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L,
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ L ≤ ENNReal.ofReal (C * ∫ x, f x ^ 2 ∂V)

/-- The geometric condition (4.1), with balls of radius `c / √L`:
`μ_L(B(ξ, c/√L)) ≤ C / k_L`. -/
def BallCondition (E : ℝ → Submodule ℝ (M → ℝ)) (μ : ℝ → Measure M) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ξ : M,
    μ L (Metric.ball ξ (c / √L)) ≤ ENNReal.ofReal (C / finrank ℝ (E L))

/-- **Definition 5.3.** The sequence of sets `A` is Logvinenko–Sereda (L–S):
`∫_M |f|² dV ≤ C ∫_{A_L} |f|² dV` for all `L ≥ 1` and `f ∈ E_L`. -/
def IsLogvinenkoSereda (V : Measure M) (E : ℝ → Submodule ℝ (M → ℝ)) (A : ℝ → Set M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L,
    ∫ x, f x ^ 2 ∂V ≤ C * ∫ x in A L, f x ^ 2 ∂V

/-- **Definition 5.4.** The sequence of sets `A` is relatively dense: for some `r > 0`,
`vol(A_L ∩ B(z, r/√L)) / vol(B(z, r/√L)) ≥ ρ > 0` for all `L ≥ 1` and `z`. -/
def IsRelativelyDense (V : Measure M) (A : ℝ → Set M) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ L : ℝ, 1 ≤ L → ∀ z : M,
    ρ ≤ V.real (A L ∩ Metric.ball z (r / √L)) / V.real (Metric.ball z (r / √L))

/-- **Definition 4.5** and the hypothesis of Theorem 4.6: the triangular family of points `Z` is a
finite union of uniformly separated families: the indices can be coloured with `N` colours such that
points of the same colour are at distance at least `ε / √L`. With `N = 1` it is the definition of a
uniformly separated family. -/
def IsFiniteUnionSeparated (N : ℕ) (Z : BL.TriangularFamily M) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 1 ≤ L → ∃ col : Fin (Z.card L) → Fin N,
    ∀ j k, j ≠ k → col j = col k → ε / √L ≤ dist (Z.pt L j) (Z.pt L k)

end Metric

/-- The constant `σ_m / (2π)^m` of Section 2, `σ_m = 2 π^{m/2} / (m Γ(m/2))`. -/
noncomputable def weylConstant (m : ℕ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) / (m * Real.Gamma ((m : ℝ) / 2)) / (2 * Real.pi) ^ m

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The norm of the gradient in coordinates, `|∇f|² = ∑ g^{ij} ∂_i f ∂_j f`, computed in the chart
at `x`. -/
noncomputable def gradNorm (f : M → ℝ) (x : M) : ℝ :=
  √(∑ i, ∑ j, (BL.metricMatrix I x (extChartAt I x x))⁻¹ i j *
    fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) (finBasis ℝ E i) *
    fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) (finBasis ℝ E j))

variable (M) in
/-- The space `E_L` of the paper: the span of the smooth functions `u` with `Δ u = -l u`,
`0 ≤ l ≤ L`. -/
def spectralSpace (L : ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ {u | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ L ∧
    ∀ x, BL.laplacian I u x = -l * u x}

end CLS
