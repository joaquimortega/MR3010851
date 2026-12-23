/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Defs
public import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Zero sets and concentration of measures

* Almost every zero of a smooth function is a zero of infinite order. Hence the zero set of a real
  analytic function that is not identically zero is a null set. The paper uses Federer's theorem on
  the `(m-1)`-dimensional measure of the zero set; the weaker fact is enough.
* A measure on `ℝ^m` with `ν(B(a, s)) ≤ C s^m` is absolutely continuous (the elementary half of
  Frostman's lemma).
* The weak limit argument in Step 5 of the proof of Proposition 5.11.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped ContDiff Topology

namespace CLS

/-- `u` vanishes to infinite order at `x`. -/
def IsFlatAt {X : Type*} [NormedAddCommGroup X] (u : X → ℝ) (x : X) : Prop :=
  ∀ n : ℕ, u =O[𝓝 x] fun y ↦ ‖y - x‖ ^ n

variable {ι : Type*} [Fintype ι]

/-- A smooth function vanishes to infinite order at almost every point of its zero set. -/
theorem ae_isFlatAt {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ ι → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) : ∀ᵐ x, x ∈ Ω → u x = 0 → IsFlatAt u x := by
  sorry

/-- The zero set of a real analytic function that is not identically zero on a connected open set
is a null set. -/
theorem volume_zeros_eq_zero {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    (hc : IsPreconnected Ω) {u : EuclideanSpace ℝ ι → ℝ} (hu : AnalyticOnNhd ℝ u Ω)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Ω) (h0 : u x₀ ≠ 0) :
    volume {x ∈ Ω | u x = 0} = 0 := by
  sorry

/-- A measure with `ν(B(a, s)) ≤ C s^m` is bounded by a multiple of Lebesgue measure. -/
theorem exists_le_smul_volume {ν : Measure (EuclideanSpace ℝ ι)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, ∀ s : ℝ, 0 < s → ν (Metric.ball a s) ≤ ENNReal.ofReal (C * s ^ Fintype.card ι)) :
    ∃ C' : ENNReal, C' ≠ ⊤ ∧ ν ≤ C' • volume := by
  sorry

/-- **Step 5 of the proof of Proposition 5.11.** Let `B_n` be subsets of the closed ball `K` of
measure at least `c > 0` for the measures `w_n dx`, with uniformly bounded densities. If `F_n → F`
uniformly on `K`, `F` is continuous and its zeros in `K` are a null set, then
`∫_{B_n} |F_n|² w_n dx` does not tend to `0`. The proof takes a weak limit `τ` of the measures
`τ_n = χ_{B_n} w_n dx`: `F = 0` `τ`-almost everywhere and `τ(B(a, s)) ≤ C s^m`. -/
theorem not_tendsto_setIntegral {R c W : ℝ} (hc : 0 < c)
    {B : ℕ → Set (EuclideanSpace ℝ ι)} (hB : ∀ n, MeasurableSet (B n))
    (hBK : ∀ n, B n ⊆ Metric.closedBall 0 R) {w : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ n, ContinuousOn (w n) (Metric.closedBall 0 R))
    (hw0 : ∀ n, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R, 0 ≤ w n x ∧ w n x ≤ W)
    (hBc : ∀ n, c ≤ ∫ x in B n, w n x) {F : ℕ → EuclideanSpace ℝ ι → ℝ}
    {F₀ : EuclideanSpace ℝ ι → ℝ} (hF : ∀ n, ContinuousOn (F n) (Metric.closedBall 0 R))
    (hF₀ : ContinuousOn F₀ (Metric.closedBall 0 R))
    (hlim : TendstoUniformlyOn F F₀ atTop (Metric.closedBall 0 R))
    (hzero : volume {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R | F₀ x = 0} = 0) :
    ¬ Tendsto (fun n ↦ ∫ x in B n, F n x ^ 2 * w n x) atTop (𝓝 0) := by
  sorry

end CLS
