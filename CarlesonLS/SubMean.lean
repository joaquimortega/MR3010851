/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.GradientEstimate
public import CarlesonLS.BL.PlancherelPolya
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lipschitz.Basic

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

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Integrals of the square of the extension over cylinders grow with the cylinder. -/
private theorem setIntegral_cylinder_mono (F : Finset S.ι) (a : S.ι → ℝ) {s₀ s₁ : ℝ}
    {A₁ A₂ : Set ℝ} {B₁ B₂ : Set M} (hA : A₁ ⊆ A₂) (hA₂ : A₂ ⊆ Set.Icc s₀ s₁) (hB : B₁ ⊆ B₂) :
    ∫ s in A₁, ∫ w in B₁, ext S F a s w ^ 2 ∂riemannianVolume I M ≤
      ∫ s in A₂, ∫ w in B₂, ext S F a s w ^ 2 ∂riemannianVolume I M := by
  have hc : Continuous fun p : ℝ × M ↦ ext S F a p.1 p.2 ^ 2 := (continuous_ext S F a).pow 2
  have hi : ∀ B : Set M, IntegrableOn (fun p : ℝ × M ↦ ext S F a p.1 p.2 ^ 2) (A₂ ×ˢ B)
      (volume.prod (riemannianVolume I M)) := fun B ↦
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (Set.prod_mono hA₂ (Set.subset_univ _))
  have hi' : ∀ B : Set M, IntegrableOn (fun s ↦ ∫ w in B, ext S F a s w ^ 2
      ∂riemannianVolume I M) A₂ := by
    intro B
    have := hi B
    rw [IntegrableOn, ← Measure.prod_restrict] at this
    exact this.integral_prod_left
  have h0 : ∀ (s : ℝ) (B : Set M), 0 ≤ ∫ w in B, ext S F a s w ^ 2 ∂riemannianVolume I M :=
    fun s B ↦ integral_nonneg fun w ↦ sq_nonneg _
  refine (integral_mono_of_nonneg (ae_of_all _ fun s ↦ h0 s B₁)
    ((hi' B₂).mono_set hA) (ae_of_all _ fun s ↦ ?_)).trans
    (setIntegral_mono_set (hi' B₂) (ae_of_all _ fun s ↦ h0 s B₂) (ae_of_all _ hA))
  exact setIntegral_mono_set
    ((continuous_ext S F a).comp (Continuous.prodMk_right s) |>.pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    (ae_of_all _ fun w ↦ sq_nonneg _) (ae_of_all _ hB)

omit [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The choice of the point in the proof of the submean value inequality: a maximum `(w₀, s₀)` of
`δⁿ u²`, where `δ` is the distance to the boundary of the cylinder. Around it, on the cylinder of
radius `d/2`, `d = δ (w₀, s₀)`, the function `u` is bounded by `2ⁿ |u s₀ w₀|`. -/
private theorem exists_point_bounded_around [ProperSpace M] {u : ℝ → M → ℝ}
    (hu : Continuous fun p : ℝ × M ↦ u p.1 p.2) {n : ℕ} (hn : n ≠ 0) {z : M} {t ρ : ℝ}
    (hρ : 0 < ρ) (h0 : u t z ≠ 0) :
    ∃ (w₀ : M) (s₀ d : ℝ), 0 < d ∧ dist z w₀ + d ≤ ρ ∧ |s₀ - t| + d ≤ ρ ∧ u s₀ w₀ ≠ 0 ∧
      ρ ^ n * u t z ^ 2 ≤ d ^ n * |u s₀ w₀| ^ 2 ∧
      ∀ w s, dist w₀ w ≤ d / 2 → |s - s₀| ≤ d / 2 → |u s w| ≤ 2 ^ n * |u s₀ w₀| := by
  set δ : M × ℝ → ℝ := fun q ↦ ρ - max (dist z q.1) |q.2 - t| with hδ
  set K : Set (M × ℝ) := Metric.closedBall z ρ ×ˢ Set.Icc (t - ρ) (t + ρ)
  have hKc : IsCompact K := (isCompact_closedBall z ρ).prod isCompact_Icc
  have hzt : (z, t) ∈ K :=
    ⟨Metric.mem_closedBall_self hρ.le, by linarith, by linarith⟩
  have huc : Continuous fun q : M × ℝ ↦ u q.2 q.1 := hu.comp continuous_swap
  have hgc : Continuous fun q : M × ℝ ↦ δ q ^ n * u q.2 q.1 ^ 2 := by
    have : Continuous δ := continuous_const.sub
      ((continuous_const.dist continuous_fst).max (continuous_snd.sub continuous_const).abs)
    exact (this.pow _).mul (huc.pow 2)
  obtain ⟨q, hqK, hmax⟩ := hKc.exists_isMaxOn ⟨_, hzt⟩ hgc.continuousOn
  set w₀ := q.1
  set s₀ := q.2
  set d := δ q
  set b := |u s₀ w₀|
  have hb2 : b ^ 2 = u s₀ w₀ ^ 2 := sq_abs _
  have hgzt : ρ ^ n * u t z ^ 2 ≤ d ^ n * b ^ 2 := by
    have h1 := hmax hzt
    have e : δ (z, t) = ρ := by simp [hδ]
    simp only [Set.mem_ofPred_eq, e] at h1
    rwa [hb2]
  have hd0 : 0 ≤ d := by
    have h1 : dist z w₀ ≤ ρ := by
      rw [dist_comm]
      exact hqK.1
    have h2 : |s₀ - t| ≤ ρ := abs_le.2 ⟨by linarith [hqK.2.1], by linarith [hqK.2.2]⟩
    exact sub_nonneg.2 (max_le h1 h2)
  have hpos : 0 < d ^ n * b ^ 2 :=
    (mul_pos (pow_pos hρ n) (sq_pos_of_ne_zero h0)).trans_le hgzt
  have hdpos : 0 < d := by
    refine lt_of_le_of_ne hd0 fun e ↦ ?_
    rw [← e, zero_pow hn, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hbne : u s₀ w₀ ≠ 0 := fun e ↦ by
    simp [b, e] at hpos
  have : d = ρ - max (dist z w₀) |s₀ - t| := rfl
  refine ⟨w₀, s₀, d, hdpos, by linarith [le_max_left (dist z w₀) |s₀ - t|],
    by linarith [le_max_right (dist z w₀) |s₀ - t|], hbne, hgzt, fun w s hw hs ↦ ?_⟩
  have h1 : dist z w ≤ dist z w₀ + d / 2 :=
    (dist_triangle z w₀ w).trans (by linarith)
  have h2 : |s - t| ≤ |s₀ - t| + d / 2 :=
    (abs_sub_le s s₀ t).trans (by linarith)
  have h3 : max (dist z w) |s - t| ≤ ρ - d / 2 := by
    refine max_le (h1.trans ?_) (h2.trans ?_)
    · linarith [le_max_left (dist z w₀) |s₀ - t|]
    · linarith [le_max_right (dist z w₀) |s₀ - t|]
  have h4 : d / 2 ≤ δ (w, s) := by
    change d / 2 ≤ ρ - max (dist z w) |s - t|
    linarith
  have hwK : (w, s) ∈ K := by
    have h5 : dist z w ≤ ρ := (le_max_left _ _).trans (h3.trans (by linarith))
    have h6 := abs_le.1 ((le_max_right (dist z w) _).trans (h3.trans (by linarith :
      ρ - d / 2 ≤ ρ)))
    refine ⟨?_, by linarith [h6.1], by linarith [h6.2]⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact h5
  have h7 : (d / 2) ^ n * u s w ^ 2 ≤ d ^ n * b ^ 2 := by
    have h8 := hmax hwK
    simp only [Set.mem_ofPred_eq] at h8
    rw [hb2]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 _)
      (sq_nonneg _)).trans h8
  have h9 : u s w ^ 2 ≤ 2 ^ n * b ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h7
    refine le_of_mul_le_mul_left (h7.trans_eq (by ring)) (pow_pos hdpos n)
  refine abs_le_of_sq_le_sq (h9.trans ?_) (by positivity)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- If `h² ≥ A` on a cylinder of radius `r ≤ 1`, then the integral of `h²` on it is at least
`A · c rᵐ · 2r`, where `c rᵐ` bounds from below the volume of the balls. -/
private theorem mul_le_setIntegral_cylinder (F : Finset S.ι) (a : S.ι → ℝ) {c r A s₀ : ℝ} {m : ℕ}
    {w₀ : M} (hr : 0 < r) (hA : 0 ≤ A)
    (hv : c * r ^ m ≤ (riemannianVolume I M).real (Metric.ball w₀ r))
    (hlow : ∀ w s, dist w₀ w ≤ r → |s - s₀| ≤ r → A ≤ ext S F a s w ^ 2) :
    A * (c * r ^ m) * (2 * r) ≤
      ∫ s in Set.Ioo (s₀ - r) (s₀ + r), ∫ w in Metric.ball w₀ r, ext S F a s w ^ 2
        ∂riemannianVolume I M := by
  have h1 : ∀ s ∈ Set.Ioo (s₀ - r) (s₀ + r), A * (c * r ^ m) ≤
      ∫ w in Metric.ball w₀ r, ext S F a s w ^ 2 ∂riemannianVolume I M := by
    intro s hs
    have hs' : |s - s₀| ≤ r := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hi : IntegrableOn (fun w ↦ ext S F a s w ^ 2) (Metric.ball w₀ r)
        (riemannianVolume I M) :=
      ((continuous_ext S F a).comp (Continuous.prodMk_right s) |>.pow 2
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have h2 := setIntegral_mono_on (integrable_const A).integrableOn hi
      measurableSet_ball fun w hw ↦ hlow w s (by rw [dist_comm]; exact (Metric.mem_ball.1 hw).le)
        hs'
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
    exact (mul_le_mul_of_nonneg_left hv hA).trans h2
  have hi : IntegrableOn
      (fun s ↦ ∫ w in Metric.ball w₀ r, ext S F a s w ^ 2 ∂riemannianVolume I M)
      (Set.Ioo (s₀ - r) (s₀ + r)) := by
    have h3 : IntegrableOn (fun p : ℝ × M ↦ ext S F a p.1 p.2 ^ 2)
        (Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Metric.ball w₀ r)
        (volume.prod (riemannianVolume I M)) :=
      (((continuous_ext S F a).pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self (Set.subset_univ _))
    rw [IntegrableOn, ← Measure.prod_restrict] at h3
    exact h3.integral_prod_left
  have h4 := setIntegral_mono_on (integrableOn_const (C := A * (c * r ^ m))
    (by simp)) hi measurableSet_Ioo h1
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at h4
  exact le_trans (le_of_eq (by ring)) h4

/-- **The submean value inequality** for `|h|²` on the cylinder of centre `(z, t)` and radius
`ρ ≤ 1`, with a constant that depends only on `M`. -/
theorem exists_sq_ext_le [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      ext S F a t z ^ 2 ≤ C / ρ ^ (finrank ℝ E + 1) *
        ∫ s in Set.Ioo (t - ρ) (t + ρ), ∫ w in Metric.ball z ρ, ext S F a s w ^ 2
          ∂riemannianVolume I M := by
  obtain ⟨C₁, κ, hC₁, hκ, hκ1, hlip⟩ := exists_abs_ext_sub_le (I := I) h
  obtain ⟨c, hc, hv⟩ := (h.isLocalized hm).exists_le_volume
  set m := finrank ℝ E
  set κ₁ := min (κ / 2) (1 / (8 * C₁ * 2 ^ (m + 1)))
  have hκ₁0 : 0 < κ₁ := lt_min (by positivity) (by positivity)
  have hκ₁κ : κ₁ ≤ κ / 2 := min_le_left _ _
  have hκ₁C : κ₁ * (8 * C₁ * 2 ^ (m + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set c' := c * κ₁ ^ (m + 1) / 2 with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨c'⁻¹, inv_pos.2 hc'0, fun F a z t ρ hρ hρ1 ↦ ?_⟩
  set u : ℝ → M → ℝ := fun s w ↦ ext S F a s w
  set J := ∫ s in Set.Ioo (t - ρ) (t + ρ), ∫ w in Metric.ball z ρ, u s w ^ 2
    ∂riemannianVolume I M
  change u t z ^ 2 ≤ c'⁻¹ / ρ ^ (m + 1) * J
  have hJ0 : 0 ≤ J := integral_nonneg fun s ↦ integral_nonneg fun w ↦ sq_nonneg _
  suffices hkey : c' * (ρ ^ (m + 1) * u t z ^ 2) ≤ J by
    have hρn : 0 < ρ ^ (m + 1) := pow_pos hρ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hρn, inv_mul_eq_div, le_div_iff₀ hc'0]
    linarith
  by_cases h0 : u t z = 0
  · simpa [h0] using hJ0
  obtain ⟨w₀, s₀, d, hdpos, hzd, htd, hune, hgzt, hbound⟩ := exists_point_bounded_around
    (u := u) (continuous_ext S F a) (Nat.succ_ne_zero m) hρ h0
  set b := |u s₀ w₀|
  have hbpos : 0 < b := abs_pos.2 hune
  have hdρ : d ≤ ρ := by linarith [dist_nonneg (x := z) (y := w₀)]
  set r := κ₁ * d with hr
  have hr0 : 0 < r := mul_pos hκ₁0 hdpos
  have hκ₁1 : κ₁ ≤ 1 := by linarith
  have hrd : r ≤ d := mul_le_of_le_one_left hdpos.le hκ₁1
  have hr1 : r ≤ 1 := hrd.trans (hdρ.trans hρ1)
  -- `u² ≥ b² / 4` on the small cylinder, by the Lipschitz estimate
  have hlow : ∀ w s, dist w₀ w ≤ r → |s - s₀| ≤ r → b ^ 2 / 4 ≤ u s w ^ 2 := by
    intro w s hw hs
    have hrκ : r ≤ κ * (d / 2) := by
      have := mul_le_mul_of_nonneg_right hκ₁κ hdpos.le
      linarith
    have h1 : |u s w - u s₀ w₀| ≤ C₁ / (d / 2) * (dist w₀ w + |s - s₀|) * (2 ^ (m + 1) * b) :=
      hlip F a w₀ s₀ (d / 2) (2 ^ (m + 1) * b) (by positivity) (by linarith) hbound w s
        (hw.trans hrκ) (hs.trans hrκ)
    have h2 : |u s w - u s₀ w₀| ≤ b / 2 := by
      refine h1.trans ?_
      have h3 : C₁ / (d / 2) * (dist w₀ w + |s - s₀|) * (2 ^ (m + 1) * b) ≤
          C₁ / (d / 2) * (r + r) * (2 ^ (m + 1) * b) := by gcongr
      refine h3.trans ?_
      have e : C₁ / (d / 2) * (r + r) * (2 ^ (m + 1) * b) =
          κ₁ * (8 * C₁ * 2 ^ (m + 1)) * (b / 2) := by
        rw [hr]
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) hκ₁C
    have h4 : b / 2 ≤ |u s w| := by
      have := abs_sub_abs_le_abs_sub (u s₀ w₀) (u s w)
      rw [abs_sub_comm] at this
      linarith
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    rw [sq_abs] at h5
    linarith
  have hsub : Metric.ball w₀ r ⊆ Metric.ball z ρ := by
    intro w hw
    rw [Metric.mem_ball, dist_comm] at hw ⊢
    linarith [dist_triangle z w₀ w]
  have hsubI : Set.Ioo (s₀ - r) (s₀ + r) ⊆ Set.Ioo (t - ρ) (t + ρ) := by
    have h2 := abs_le.1 (le_sub_iff_add_le.2 htd)
    exact Set.Ioo_subset_Ioo (by linarith [h2.1]) (by linarith [h2.2])
  have hsmall := mul_le_setIntegral_cylinder (I := I) F a (A := b ^ 2 / 4) hr0 (by positivity)
    (hv r hr0 hr1 w₀) hlow
  have hbig := hsmall.trans (setIntegral_cylinder_mono (I := I) F a hsubI
    Set.Ioo_subset_Icc_self hsub)
  have e : b ^ 2 / 4 * (c * r ^ m) * (2 * r) = c' * (d ^ (m + 1) * b ^ 2) := by
    rw [hc', hr]
    ring_nf
  rw [e] at hbig
  exact (mul_le_mul_of_nonneg_left hgzt hc'0.le).trans hbig

/-- **(3.1)**: `|f(z)|² ≤ C_r L^{(m+1)/2} ∫_{B(z, r/√L) × I_r} |h|²`, with `Λ = √L`. -/
theorem exists_sq_le_cylinder [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ}
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      f z ^ 2 ≤ C * Λ ^ (finrank ℝ E + 1) *
        ∫ s in Set.Ioo (-(r / Λ)) (r / Λ), ∫ w in Metric.ball z (r / Λ), harmonicExt S Λ f s w ^ 2
          ∂riemannianVolume I M := by
  obtain ⟨C, hC, hsub⟩ := exists_sq_ext_le (I := I) h hm
  set n := finrank ℝ E + 1
  have hmin : 0 < min r 1 := lt_min hr one_pos
  refine ⟨C / min r 1 ^ n, by positivity, fun Λ hΛ f hf z ↦ ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set ρ := min r 1 / Λ with hρ
  have hρ0 : 0 < ρ := div_pos hmin hΛ0
  have hρ1 : ρ ≤ 1 := (div_le_one hΛ0).2 ((min_le_right _ _).trans hΛ)
  have hρr : ρ ≤ r / Λ := div_le_div_of_nonneg_right (min_le_left _ _) hΛ0.le
  have h1 := hsub (S.idx Λ) (S.coef f) z 0 ρ hρ0 hρ1
  rw [show ext S (S.idx Λ) (S.coef f) 0 z = f z from harmonicExt_zero S hf z, zero_sub,
    zero_add] at h1
  have e : C / ρ ^ n = C / min r 1 ^ n * Λ ^ n := by
    rw [hρ, div_pow, div_div_eq_mul_div]
    ring
  rw [e] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact setIntegral_cylinder_mono (I := I) _ _ (Set.Ioo_subset_Ioo (neg_le_neg hρr) hρr)
    Set.Ioo_subset_Icc_self (Metric.ball_subset_ball hρr)

/-- **Lemma 3.5**: `|∇f(z)|² ≤ C_r L^{(m+3)/2} ∫_{B(z, r/√L) × I_r} |h|²`. -/
theorem lemma35 [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      ‖mgradient I f z‖ ^ 2 ≤ C * Λ ^ (finrank ℝ E + 3) *
        ∫ s in Set.Ioo (-(r / Λ)) (r / Λ), ∫ w in Metric.ball z (r / Λ), harmonicExt S Λ f s w ^ 2
          ∂riemannianVolume I M := by
  obtain ⟨C₀, hC₀, hsub⟩ := exists_sq_ext_le (I := I) h hm
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_energy_le (I := I) h
  set n := finrank ℝ E + 1
  have hmin : 0 < min r 1 := lt_min hr one_pos
  refine ⟨9 * C₁ ^ 2 * C₀ * 2 ^ n / min r 1 ^ (n + 2), by positivity, fun Λ hΛ f hf z ↦ ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set ρ := min r 1 / Λ with hρ
  have hρ0 : 0 < ρ := div_pos hmin hΛ0
  have hρ1 : ρ ≤ 1 := (div_le_one hΛ0).2 ((min_le_right _ _).trans hΛ)
  have hρr : ρ ≤ r / Λ := div_le_div_of_nonneg_right (min_le_left _ _) hΛ0.le
  set F := S.idx Λ
  set a := S.coef (μ := riemannianVolume I M) f
  set J := ∫ s in Set.Ioo (-ρ) ρ, ∫ w in Metric.ball z ρ, ext S F a s w ^ 2
    ∂riemannianVolume I M
  have : 0 ≤ J := integral_nonneg fun s ↦ integral_nonneg fun w ↦ sq_nonneg _
  set A := C₀ / (ρ / 2) ^ n * J with hA
  have hA0 : 0 ≤ A := by positivity
  have hB : ∀ w s, dist z w ≤ ρ / 2 → |s - 0| ≤ ρ / 2 → |ext S F a s w| ≤ √A := by
    intro w s hw hs
    rw [sub_zero] at hs
    have hs' := abs_le.1 hs
    refine Real.abs_le_sqrt ((hsub F a w s (ρ / 2) (by positivity) (by linarith)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_cylinder_mono (I := I) F a
      (Set.Ioo_subset_Ioo (by linarith) (by linarith)) Set.Ioo_subset_Icc_self fun w' hw' ↦ ?_
    rw [Metric.mem_ball] at hw' ⊢
    rw [dist_comm] at hw
    linarith [dist_triangle w' w z]
  have h1 := hgrad F a z 0 (ρ / 2) √A (by positivity) hB
  have e0 : ext S F a 0 = f := funext fun x ↦ harmonicExt_zero S hf x
  have h2 : ‖mgradient I f z‖ ^ 2 ≤ energy S F a 0 z := by
    unfold energy
    rw [e0]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h3 : C₁ * ((1 + ρ / 2) / (ρ / 2)) ≤ C₁ * (3 / ρ) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [div_le_div_iff₀ (by positivity) hρ0]
    have := mul_le_mul_of_nonneg_left hρ1 hρ0.le
    linarith
  have h4 : ‖mgradient I f z‖ ^ 2 ≤ (C₁ * (3 / ρ)) ^ 2 * A := by
    refine h2.trans (h1.trans ?_)
    rw [mul_pow, Real.sq_sqrt hA0]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) hA0
  have e : (C₁ * (3 / ρ)) ^ 2 * A =
      9 * C₁ ^ 2 * C₀ * 2 ^ n / min r 1 ^ (n + 2) * Λ ^ (n + 2) * J := by
    rw [hA, hρ]
    simp only [div_pow, mul_pow, pow_add]
    field_simp
    ring
  rw [e] at h4
  have e' : finrank ℝ E + 3 = n + 2 := by omega
  rw [e']
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact setIntegral_cylinder_mono (I := I) _ _ (Set.Ioo_subset_Ioo (neg_le_neg hρr) hρr)
    Set.Ioo_subset_Icc_self (Metric.ball_subset_ball hρr)

/-- **Proposition 3.4**: `‖∇f‖_∞ ≤ C √k_L √L ‖f‖₂`. -/
theorem proposition34 [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      ‖mgradient I f z‖ ≤ C * √(finrank ℝ (S.E Λ)) * Λ *
        √(∫ x, f x ^ 2 ∂riemannianVolume I M) := by
  obtain ⟨C, hC, h35⟩ := lemma35 (I := I) h hm one_pos
  obtain ⟨c, _, hc, -, hk⟩ := (h.isLocalized hm).exists_finrank_bounds
  refine ⟨√(C * (2 * Real.exp 2) / c), Real.sqrt_pos.2 (by positivity), fun Λ hΛ f hf z ↦ ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set Q := ∫ x, f x ^ 2 ∂riemannianVolume I M
  have : 0 ≤ Q := integral_nonneg fun x ↦ sq_nonneg _
  set T := ∫ s in Set.Ioo (-(1 / Λ)) (1 / Λ), ∫ w, harmonicExt S Λ f s w ^ 2
    ∂riemannianVolume I M
  have hT' : Λ * T ≤ 2 * Real.exp 2 * Q := by
    have := (proposition31 S hΛ0 one_pos hf).2
    rwa [show 2 * (1 : ℝ) * Real.exp (2 * 1) = 2 * Real.exp 2 by norm_num] at this
  have h1 : ‖mgradient I f z‖ ^ 2 ≤ C * Λ ^ (finrank ℝ E + 3) * T := by
    refine (h35 Λ hΛ f hf z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := setIntegral_cylinder_mono (I := I) (S := S) (S.idx Λ) (S.coef f)
      (A₁ := Set.Ioo (-(1 / Λ)) (1 / Λ)) subset_rfl Set.Ioo_subset_Icc_self
      (Set.subset_univ (Metric.ball z (1 / Λ)))
    simp only [setIntegral_univ] at this
    exact this
  have h2 : ‖mgradient I f z‖ ^ 2 ≤
      C * (2 * Real.exp 2) / c * finrank ℝ (S.E Λ) * Λ ^ 2 * Q := by
    have e : C * Λ ^ (finrank ℝ E + 3) * T = C * Λ ^ 2 * Λ ^ finrank ℝ E * (Λ * T) := by ring
    have h3 : Λ ^ finrank ℝ E ≤ finrank ℝ (S.E Λ) / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (hk Λ hΛ).1
    have hT0 : 0 ≤ T := integral_nonneg fun s ↦ integral_nonneg fun w ↦ sq_nonneg _
    refine (h1.trans_eq e).trans ((mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hT'
      (mul_nonneg hΛ0.le hT0) (by positivity)).trans_eq (by ring))
  have h4 := Real.le_sqrt_of_sq_le h2
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ0.le] at h4

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The spectral gap: the positive frequencies are bounded from below. -/
private theorem exists_pos_le_lam : ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ i, 0 < S.lam i → s₁ ≤ S.lam i := by
  set F₀ := (S.idx 1).filter (fun i ↦ 0 < S.lam i)
  have hne : (insert 1 (F₀.image S.lam)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 (F₀.image S.lam)).min' hne, ?_, fun i hi ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hi).2
  · rcases le_or_gt (S.lam i) 1 with h1 | h1
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨S.mem_idx.2 h1, hi⟩)))
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans h1.le

omit [IsRiemannianManifold I M] in
/-- An eigenfunction with `Δ u = -σ² u` is orthogonal to the `φ_i` of other frequencies. -/
private theorem coef_eq_zero_of_lam_ne (h : S.IsLaplace I) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (heig : ∀ x, laplaceBeltrami I u x = -σ ^ 2 * u x) {i : S.ι} (hi : S.lam i ≠ σ) :
    S.coef u i = 0 := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have hg := integral_mul_laplaceBeltrami_right_eq_left (I := I) (f := u) (g := S.φ i)
    (hu.of_le h2) (HasCompactSupport.of_compactSpace _) ((h.contMDiff i).of_le h2)
  have hL : (fun y ↦ u y * laplaceBeltrami I (S.φ i) y) =
      fun y ↦ -S.lam i ^ 2 * (u y * S.φ i y) := by
    funext y
    rw [h.laplaceBeltrami_eq]
    ring
  have hR : (fun y ↦ laplaceBeltrami I u y * S.φ i y) =
      fun y ↦ -σ ^ 2 * (u y * S.φ i y) := by
    funext y
    rw [heig]
    ring
  rw [hL, hR, integral_const_mul, integral_const_mul] at hg
  have hmul : (S.lam i ^ 2 - σ ^ 2) * S.coef u i = 0 := by
    unfold BL.SpectralSystem.coef
    linear_combination -hg
  refine (mul_eq_zero.1 hmul).resolve_left fun h0 ↦ hi ?_
  exact (sq_eq_sq₀ (S.lam_nonneg i) hσ0).1 (sub_eq_zero.1 h0)

omit [IsRiemannianManifold I M] in
/-- The functions of `E_0` have vanishing gradient. -/
private theorem mgradient_eq_zero_of_mem_E_zero (h : S.IsLaplace I) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (huE : u ∈ S.E 0) (x : M) : mgradient I u x = 0 := by
  have hint : ∫ y, ‖mgradient I u y‖ ^ 2 ∂riemannianVolume I M = 0 := by
    rw [h.integral_norm_mgradient_sq huE]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have : S.lam i = 0 := le_antisymm (S.mem_idx.1 hi) (S.lam_nonneg i)
    rw [this]
    ring
  have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have hc : Continuous fun y ↦ ‖mgradient I u y‖ ^ 2 :=
    (continuous_norm_mgradient (I := I) (hu.of_le h1)).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg ‖mgradient I u y‖)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hint
  have h0 := (hc.ae_eq_iff_eq (riemannianVolume I M) continuous_const).1 hae
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h0 x))

/-- **Corollary 3.3** (Bernstein's inequality for an eigenfunction): `‖∇u‖_∞ ≤ C √l ‖u‖_∞` if
`Δ u = -l u`. -/
theorem corollary33 (h : S.IsLaplace I) : ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (l : ℝ),
    ContMDiff I 𝓘(ℝ) ∞ u → 0 ≤ l → (∀ x, laplaceBeltrami I u x = -l * u x) →
      ∀ B : ℝ, (∀ x, |u x| ≤ B) → ∀ x, ‖mgradient I u x‖ ≤ C * √l * B := by
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_energy_le (I := I) h
  obtain ⟨s₁, hs₁0, hs₁⟩ := exists_pos_le_lam (S := S)
  refine ⟨C₁ * Real.exp 1 * (1 + 1 / s₁), by positivity, fun u l hu hl heig B hB x ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  set σ := √l
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσl : σ ^ 2 = l := Real.sq_sqrt hl
  have heig' : ∀ y, laplaceBeltrami I u y = -σ ^ 2 * u y := fun y ↦ by rw [heig, hσl]
  have huE : u ∈ S.E σ := by
    rw [h.E_eq]
    exact Submodule.subset_span ⟨hu, σ, hσ0, le_rfl, heig'⟩
  have hcoef (i : S.ι) (hi : S.lam i ≠ σ) : S.coef u i = 0 :=
    coef_eq_zero_of_lam_ne h hu hσ0 heig' hi
  rcases hσ0.eq_or_lt with hσz | hσpos
  · rw [mgradient_eq_zero_of_mem_E_zero h hu (hσz ▸ huE), norm_zero]
    positivity
  by_cases hzero : ∀ i ∈ S.idx σ, S.coef u i = 0
  · have e : u = fun _ ↦ 0 := funext fun y ↦ by
      rw [S.eq_sum_coef huE y]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_mul]
    have h2 : mgradient I u x = 0 := by
      rw [e, mgradient_const]
      rfl
    rw [h2, norm_zero]
    positivity
  push Not at hzero
  obtain ⟨j, -, hj⟩ := hzero
  have hs : s₁ ≤ σ := by
    have e : S.lam j = σ := by_contra fun hne ↦ hj (hcoef j hne)
    exact e ▸ hs₁ j (e ▸ hσpos)
  have hext (s : ℝ) (y : M) : ext S (S.idx σ) (S.coef u) s y = Real.exp (σ * s) * u y := by
    rw [S.eq_sum_coef huE y, ext, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : S.lam i = σ
    · rw [hi]
      ring
    · rw [hcoef i hi]
      ring
  have h1 := hgrad (S.idx σ) (S.coef u) x 0 (1 / σ) (Real.exp 1 * B) (by positivity)
    fun w s _ hs' ↦ by
      rw [hext, abs_mul, Real.abs_exp]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hB w) (abs_nonneg _) (Real.exp_pos _).le
      rw [sub_zero] at hs'
      have := mul_le_mul_of_nonneg_left ((le_abs_self s).trans hs') hσ0
      rwa [mul_one_div_cancel hσpos.ne'] at this
  have e0 : ext S (S.idx σ) (S.coef u) 0 = u := funext fun y ↦ by
    rw [hext, mul_zero, Real.exp_zero, one_mul]
  have h2 : ‖mgradient I u x‖ ^ 2 ≤ energy S (S.idx σ) (S.coef u) 0 x := by
    unfold energy
    rw [e0]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h3 := abs_le_of_sq_le_sq (h2.trans h1) (by positivity)
  rw [abs_norm] at h3
  refine h3.trans ?_
  have h4 : (1 + 1 / σ) / (1 / σ) ≤ (1 + 1 / s₁) * σ := by
    have e : (1 + 1 / σ) / (1 / σ) = σ + 1 := by field_simp
    have h5 : 1 ≤ 1 / s₁ * σ := by
      rw [one_div_mul_eq_div, one_le_div hs₁0]
      exact hs
    rw [e]
    linarith
  have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC₁.le)
    (mul_nonneg (Real.exp_pos 1).le hB0)
  exact h6.trans_eq (by ring)

/-- The inequality `‖∇f‖_∞ ≤ C √L ‖f‖_∞` for `f ∈ E_L`, which the paper states as a conjecture. -/
theorem exists_bernstein_sup [Nonempty M] (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x, ‖mgradient I f x‖ ≤ C * Λ * B := by
  obtain ⟨C, hC, hb⟩ := (h.isLocalized hm).exists_bernstein
  refine ⟨C, hC, fun Λ hΛ f hf B hB x ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have h0 : 0 ≤ C * Λ * B := by positivity
  have : IsManifold I 1 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hlip : LipschitzWith (C * Λ * B).toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [Real.coe_toNNReal _ h0, Real.dist_eq]
    exact (hb Λ hΛ f hf B hB y z).trans_eq (by ring)
  have := hlip.norm_mgradient_le (I := I) x
  rwa [Real.coe_toNNReal _ h0] at this

omit [IsRiemannianManifold I M] in
/-- The `L²` Bernstein inequality: `‖∇f‖₂ ≤ √L ‖f‖₂` for `f ∈ E_L`. -/
theorem integral_norm_mgradient_sq_le (h : S.IsLaplace I) {Λ : ℝ} {f : M → ℝ}
    (hf : f ∈ S.E Λ) :
    ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M ≤
      Λ ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  rw [h.integral_norm_mgradient_sq hf, S.integral_sq_eq_sum hf, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (S.lam_nonneg i) (S.mem_idx.1 hi) 2) (sq_nonneg _)

end CLS
