/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.HarmonicLimit
public import CarlesonLS.ZeroSet

/-!
# Unique continuation from a point

If `u` solves `∑ ∂_i (A_{ij} ∂_j u) + V u = 0` near the origin of `ℝ^d`, with `A` smooth, symmetric
and `A(0) = 1`, and `u` vanishes to infinite order at `0`, then `u = 0` near `0`. This is a theorem
of Aronszajn. The proof uses the monotonicity of the frequency function (Almgren, Garofalo and Lin),
with the weights `(s - |x|²)_+^k`, so that only integrals over `ℝ^d` appear.

The paper needs it for the bounded values of `L` in Proposition 5.11, where its proof has a gap: if
the sequence `L_n` in Step 1 is bounded, the limit function is not harmonic for a flat metric.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped ContDiff Topology

namespace CLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strong unique continuation** for second order elliptic equations with smooth coefficients. -/
theorem eventually_eq_zero_of_isFlatAt {R : ℝ} (hR : 0 < R)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) (Metric.ball 0 R))
    (hAs : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R, (A x).IsSymm) (hA0 : A 0 = 1)
    {V : EuclideanSpace ℝ ι → ℝ} (hV : ContDiffOn ℝ ∞ V (Metric.ball 0 R))
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 R))
    (heq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R, divForm A u x + V x * u x = 0)
    (hflat : IsFlatAt u 0) : ∀ᶠ x in 𝓝 0, u x = 0 := by
  sorry

end CLS
