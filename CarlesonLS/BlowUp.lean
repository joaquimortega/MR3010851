/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.AdaptedChart
public import CarlesonLS.SubMean
public import CarlesonLS.BlowUp.Steps

/-!
# The local estimate (5.4)

This is the main step of Proposition 5.11, by compactness: if (5.4) fails, suitable rescalings of
the harmonic extensions converge to a harmonic function in a ball of `ℝ^{m+1}` which vanishes on a
set of positive measure of `ℝ^m`, but not at the origin.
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
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- The set `D = D_{ε, ρ, f}` of the proof of Proposition 5.11:
`|f(z)|² ≥ ε ⨍_{B(z, ρ) × (-ρ, ρ)} |h|²`, where `h` is the harmonic extension of `f`. -/
def goodSet (S : BL.SpectralSystem M (riemannianVolume I M)) (Λ ε ρ : ℝ) (f : M → ℝ) : Set M :=
  {z | ε * ((2 * ρ * (riemannianVolume I M).real (Metric.ball z ρ))⁻¹ *
    ∫ s in Set.Ioo (-ρ) ρ, ∫ w in Metric.ball z ρ, harmonicExt S Λ f s w ^ 2
      ∂riemannianVolume I M) ≤ f z ^ 2}

/-- There are no sequences as in the negation of (5.4), with centres `w_n = Θ(x_n)` in one chart,
`x_n → 0`, radii `ρ_n → 0` and constants `N_n → ∞`. All the conditions hold for every `n`. -/
private theorem false_of_seq (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) {w₀ : M} (c : AdaptedChart I w₀) {Λ ρ N : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E))} {f : ℕ → M → ℝ} {A : ℕ → Set M}
    (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) (h64 : ∀ n, 64 * ρ n ≤ 1)
    (hx0 : Tendsto x atTop (𝓝 0)) (hx : ∀ n, ‖x n‖ + 16 * ρ n < c.R / 2)
    (hd : ∀ n, dist (c.Θ (x n)) w₀ + ρ n ≤ c.R / 2) (hf : ∀ n, f n ∈ S.E (Λ n))
    (hA : ∀ n, MeasurableSet (A n))
    (hgood : ∀ n, c.Θ (x n) ∈ goodSet S (Λ n) ε (64 * ρ n) (f n))
    (hdens : ∀ n, δ * (riemannianVolume I M).real (Metric.ball (c.Θ (x n)) (ρ n)) ≤
      (riemannianVolume I M).real (A n ∩ Metric.ball (c.Θ (x n)) (ρ n)))
    (hN : ∀ n, 0 < N n) (hNtop : Tendsto N atTop atTop)
    (hbad : ∀ n, N n / (riemannianVolume I M).real (Metric.ball (c.Θ (x n)) (ρ n)) *
      ∫ y in A n ∩ Metric.ball (c.Θ (x n)) (ρ n), f n y ^ 2 ∂riemannianVolume I M <
        f n (c.Θ (x n)) ^ 2) : False := by
  obtain ⟨B, hB0, hB⟩ := BlowUp.exists_abs_ext_le_of_good (S := S) h hm hε
  obtain ⟨C₁, κ, hC₁, hκ, -, hlip⟩ := exists_abs_ext_sub_le h
  have hf0 (n : ℕ) (z : M) : ext S (S.idx (Λ n)) (S.coef (f n)) 0 z = f n z :=
    harmonicExt_zero S (hf n) z
  have hfc (n : ℕ) : Continuous (f n) :=
    ((continuous_ext S (S.idx (Λ n)) (S.coef (f n))).comp (Continuous.prodMk_right 0)).congr
      (hf0 n)
  have hfw (n : ℕ) : f n (c.Θ (x n)) ≠ 0 := by
    intro h0
    have h1 := hbad n
    rw [h0, zero_pow two_ne_zero] at h1
    exact h1.not_ge (mul_nonneg (div_nonneg (hN n).le measureReal_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  -- the rescaled functions, their bound and their equicontinuity
  set G : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit) → ℝ := fun n X ↦
    |f n (c.Θ (x n))|⁻¹ * ext S (S.idx (Λ n)) (S.coef (f n)) (ρ n * BlowUp.time X)
      (c.Θ (x n + ρ n • BlowUp.spatial X)) with hG
  have hbounds (n : ℕ) := BlowUp.rescaled_bounds (S := S) hC₁ hκ hlip c (S.idx (Λ n))
    (S.coef (f n)) (B := B) (hρ n) (h64 n) (hx n) (abs_pos.2 (hfw n))
    (hB (Λ n) (ρ n) (f n) _ (hρ n) (h64 n) (hgood n)) (G n) (fun _ ↦ rfl)
  obtain ⟨G₀, σ, hσ, -, hlim⟩ := BlowUp.exists_tendstoUniformlyOn_subseq
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8) (G := G) (B := B)
    (L := 3 * C₁ * B / 16) (δ := 8 * κ) (by positivity) (by positivity)
    (fun n ↦ (hbounds n).1) (fun n ↦ (hbounds n).2)
  have hσtop := hσ.tendsto_atTop
  -- the limit is harmonic
  have hmaps (n : ℕ) : Set.MapsTo (fun X ↦ x n + ρ n • BlowUp.spatial X)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8) (Metric.ball 0 c.R) := by
    intro X hX
    rw [mem_ball_zero_iff] at hX ⊢
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add_right ?_ _))
      ((hx n).trans (by linarith [c.R_pos]))
    rw [norm_smul, Real.norm_of_nonneg (hρ n).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [BlowUp.norm_spatial_le X]) (hρ n).le
  have hharm : InnerProductSpace.HarmonicOnNhd G₀ (Metric.ball 0 8) :=
    BlowUp.harmonicOnNhd_of_tendsto_rescaled h c (fun n ↦ S.idx (Λ (σ n)))
      (fun n ↦ S.coef (f (σ n))) (fun n ↦ |f (σ n) (c.Θ (x (σ n)))|⁻¹)
      (x := fun n ↦ x (σ n)) (ρ := fun n ↦ ρ (σ n)) (fun n ↦ hρ _) (hρ0.comp hσtop)
      (hx0.comp hσtop) (fun n ↦ hmaps _) (G := fun n ↦ G (σ n)) (fun _ _ ↦ rfl)
      (hlim.mono Metric.ball_subset_closedBall)
  -- the restriction to `s = 0`
  set F₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun y ↦ G₀ (BlowUp.embed y) with hF₀def
  have hembed : Set.MapsTo BlowUp.embed (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 8)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8) := fun y hy ↦ by
    rwa [mem_ball_zero_iff, BlowUp.norm_embed, ← mem_ball_zero_iff]
  have hF₀an : AnalyticOnNhd ℝ F₀ (Metric.ball 0 8) :=
    hharm.analyticOnNhd.comp (fun y _ ↦ BlowUp.embed.analyticAt y) hembed
  have hF₀0 : F₀ 0 ≠ 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) ∈ Metric.closedBall 0 8 :=
      Metric.mem_closedBall_self (by norm_num)
    have h1 (n : ℕ) : G n 0 ^ 2 = 1 := by
      simp only [hG, map_zero, mul_zero, smul_zero, add_zero, hf0, mul_pow, inv_pow, sq_abs]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (hfw n))
    have h2 : G₀ 0 ^ 2 = 1 := tendsto_nhds_unique ((hlim.tendsto_at h0).pow 2)
      (by simp only [h1]; exact tendsto_const_nhds)
    intro h3
    rw [hF₀def] at h3
    simp only [map_zero] at h3
    rw [h3] at h2
    norm_num at h2
  have hzeros : volume {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 2 |
      F₀ y = 0} = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_zeros_eq_zero Metric.isOpen_ball
      (convex_ball _ _).isPreconnected hF₀an (Metric.mem_ball_self (by norm_num)) hF₀0)
    exact ⟨Metric.closedBall_subset_ball (by norm_num) hy.1, hy.2⟩
  have hembed2 : Set.MapsTo BlowUp.embed
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8) := fun y hy ↦ by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [BlowUp.norm_embed]
    linarith
  have htrace : TendstoUniformlyOn
      (fun n y ↦ |f (σ n) (c.Θ (x (σ n)))|⁻¹ * f (σ n) (c.Θ (x (σ n) + ρ (σ n) • y))) F₀
      atTop (Metric.closedBall 0 2) := by
    refine ((hlim.comp BlowUp.embed).mono hembed2).congr (Eventually.of_forall fun n y _ ↦ ?_)
    simp only [hG, Function.comp_apply, BlowUp.spatial_embed, BlowUp.time_apply,
      BlowUp.embed_inr, mul_zero, hf0]
  exact BlowUp.false_of_tendsto_trace h hm hδ c (fun n ↦ hρ (σ n))
    (fun n ↦ by linarith [h64 (σ n), hρ (σ n)]) (fun n ↦ hx _) (fun n ↦ hd _) (fun n ↦ hfc _)
    (fun n ↦ hfw _) (fun n ↦ hA _) (fun n ↦ hdens _) (fun n ↦ hN _) (hNtop.comp hσtop)
    (fun n ↦ hbad _) (hF₀an.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
    hzeros htrace

/-- **The estimate (5.4)** for `L` large: if `A` has density at least `δ` in `B(w, r/√L)`, then
`|f(w)|² ≤ C / vol(B(w, r/√L)) ∫_{A ∩ B(w, r/√L)} |f|²` for `w ∈ D`. Here `D` is defined with the
radius `64 r/√L`, larger than the radius of the density of `A`. -/
theorem exists_local_estimate (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r ε δ : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Λ₀ C : ℝ, 1 ≤ Λ₀ ∧ 0 < C ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ f ∈ S.E Λ, ∀ A : Set M, MeasurableSet A →
      ∀ w ∈ goodSet S Λ ε (64 * r / Λ) f,
        δ * (riemannianVolume I M).real (Metric.ball w (r / Λ)) ≤
          (riemannianVolume I M).real (A ∩ Metric.ball w (r / Λ)) →
        f w ^ 2 ≤ C / (riemannianVolume I M).real (Metric.ball w (r / Λ)) *
          ∫ x in A ∩ Metric.ball w (r / Λ), f x ^ 2 ∂riemannianVolume I M := by
  by_contra! H
  have H' (n : ℕ) := H (n + 1) (n + 1) (le_add_of_nonneg_left n.cast_nonneg) n.cast_add_one_pos
  choose Λ hΛ f hf A hA w hgood hdens hbad using H'
  obtain ⟨w₀, -, τ, hτ, hw⟩ := isCompact_univ.tendsto_subseq (x := w) fun n ↦ Set.mem_univ _
  obtain ⟨c⟩ := nonempty_adaptedChart I w₀
  have hN : Tendsto (fun n ↦ (τ n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hτ.tendsto_atTop)
  set ρ : ℕ → ℝ := fun n ↦ r / Λ (τ n) with hρdef
  have hΛ0 (n : ℕ) : 0 < Λ n := lt_of_lt_of_le n.cast_add_one_pos (hΛ n)
  have hρ0 : Tendsto ρ atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n ↦ hΛ (τ n)) hN).const_div_atTop r
  have hdist : Tendsto (fun n ↦ dist (w (τ n)) w₀) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hw
  -- the preimages of the centres
  have hpre : ∀ n, ∃ y : EuclideanSpace ℝ (Fin (finrank ℝ E)),
      w (τ n) ∈ Metric.ball w₀ (c.R / 2) → y ∈ Metric.ball 0 c.R ∧ c.Θ y = w (τ n) := by
    intro n
    by_cases hn : w (τ n) ∈ Metric.ball w₀ (c.R / 2)
    · obtain ⟨y, hy⟩ := c.ball_subset hn
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose x hx using hpre
  have hR2 : 0 < c.R / 2 := by linarith [c.R_pos]
  have hev : ∀ᶠ n in atTop, x n ∈ Metric.ball 0 c.R ∧ c.Θ (x n) = w (τ n) := by
    filter_upwards [hdist.eventually_lt_const hR2] with n hn
    exact hx n (Metric.mem_ball.2 hn)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hdist.const_mul 2)
    filter_upwards [hev] with n hn
    have h1 := c.le_dist _ hn.1 0 (Metric.mem_ball_self c.R_pos)
    rwa [sub_zero, hn.2, c.map_zero] at h1
  have h1 : ∀ᶠ n in atTop, 64 * ρ n ≤ 1 := by
    have h := hρ0.const_mul 64
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  have h2 : ∀ᶠ n in atTop, ‖x n‖ + 16 * ρ n < c.R / 2 := by
    have h := hx0.norm.add (hρ0.const_mul 16)
    rw [norm_zero, mul_zero, add_zero] at h
    exact h.eventually_lt_const hR2
  have h3 : ∀ᶠ n in atTop, dist (w (τ n)) w₀ + ρ n ≤ c.R / 2 := by
    have h := hdist.add hρ0
    rw [add_zero] at h
    exact h.eventually_le_const hR2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (h1.and (h2.and h3)))
  have hge (n : ℕ) : n₀ ≤ n + n₀ := Nat.le_add_left _ _
  have hshift := tendsto_add_atTop_nat n₀
  have hwx (n : ℕ) : c.Θ (x (n + n₀)) = w (τ (n + n₀)) := (hn₀ _ (hge n)).1.2
  refine false_of_seq (S := S) h hm hε hδ c (Λ := fun n ↦ Λ (τ (n + n₀)))
    (ρ := fun n ↦ ρ (n + n₀)) (N := fun n ↦ (τ (n + n₀) : ℝ) + 1) (x := fun n ↦ x (n + n₀))
    (f := fun n ↦ f (τ (n + n₀))) (A := fun n ↦ A (τ (n + n₀)))
    (fun n ↦ div_pos hr (hΛ0 _)) (hρ0.comp hshift) (fun n ↦ (hn₀ _ (hge n)).2.1)
    (hx0.comp hshift) (fun n ↦ (hn₀ _ (hge n)).2.2.1) (fun n ↦ ?_) (fun n ↦ hf _)
    (fun n ↦ hA _) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ Nat.cast_add_one_pos _)
    (hN.comp hshift) (fun n ↦ ?_)
  · rw [hwx]
    exact (hn₀ _ (hge n)).2.2.2
  · rw [hwx, hρdef]
    simp only [← mul_div_assoc]
    exact hgood _
  · rw [hwx]
    exact hdens _
  · rw [hwx]
    exact hbad _

end CLS
