/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.SubMean

/-!
# Characterization of the Carleson measures (Section 4)

Lemma 4.4, Theorem 4.2 (= Theorem 1.2), Theorem 4.6 (Plancherel–Pólya) and Remark 4.7, for the
spaces `E_L = S.E (√L)`.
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

/-- **Lemma 4.4.** In (4.1) the radius `1/√L` can be replaced by `c/√L`, `0 < c < 1`. -/
theorem lemma44 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    BallCondition (fun L ↦ S.E (√L)) μ 1 ↔ BallCondition (fun L ↦ S.E (√L)) μ c := by
  have hΛ : ∀ L : ℝ, 1 ≤ L → 1 ≤ √L := fun L hL ↦ Real.one_le_sqrt.2 hL
  constructor
  · rintro ⟨C, hC, H⟩
    refine ⟨C, hC, fun L hL ξ ↦ (measure_mono (Metric.ball_subset_ball ?_)).trans (H L hL ξ)⟩
    exact div_le_div_of_nonneg_right hc1.le (Real.sqrt_nonneg _)
  · rintro ⟨C, hC, H⟩
    obtain ⟨N, hN, hcard⟩ := (h.isLocalized hm).exists_card_ball_le hc
    set N₀ := N * (1 + 1) ^ finrank ℝ E
    have : 0 < N₀ := by positivity
    refine ⟨(⌊N₀⌋₊ + 1) * C, by positivity, fun L hL ξ ↦ ?_⟩
    have hL1 := hΛ L hL
    set Λ := √L
    set P : ℕ → Prop := fun n ↦ ∃ x : Fin n → M, (∀ j, x j ∈ Metric.ball ξ (1 / Λ)) ∧
      ∀ i j, i ≠ j → c / Λ ≤ dist (x i) (x j)
    have hbound : ∀ n, P n → n ≤ ⌊N₀⌋₊ := by
      rintro n ⟨x, hx, hsep⟩
      have h1 := hcard Λ hL1 n x hsep 1 one_pos ξ
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hx), Nat.card_fin] at h1
      exact Nat.le_floor h1
    have h0 : P 0 := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    classical
    set n := Nat.findGreatest P ⌊N₀⌋₊
    obtain ⟨x, hx, hsep⟩ : P n := Nat.findGreatest_spec (Nat.zero_le _) h0
    have hcover : Metric.ball ξ (1 / Λ) ⊆ ⋃ j, Metric.ball (x j) (c / Λ) := by
      intro y hy
      by_contra hy'
      simp only [Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hy'
      have h1 : P (n + 1) := by
        refine ⟨Fin.cons y x, fun j ↦ ?_, fun i j hij ↦ ?_⟩
        · cases j using Fin.cases with
          | zero => simpa using hy
          | succ j => simpa using hx j
        · cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j => simpa using hy' j
          | succ i =>
            cases j using Fin.cases with
            | zero =>
              rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
              exact hy' i
            | succ j => simpa using hsep i j fun e ↦ hij (e ▸ rfl)
      have h2 := Nat.le_findGreatest (hbound _ h1) h1
      omega
    calc μ L (Metric.ball ξ (1 / Λ)) ≤ μ L (⋃ j, Metric.ball (x j) (c / Λ)) :=
          measure_mono hcover
      _ ≤ ∑ j, μ L (Metric.ball (x j) (c / Λ)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, ENNReal.ofReal (C / finrank ℝ (S.E Λ)) :=
          Finset.sum_le_sum fun j _ ↦ H L hL (x j)
      _ = ENNReal.ofReal (n * (C / finrank ℝ (S.E Λ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((⌊N₀⌋₊ + 1) * C / finrank ℝ (S.E Λ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Nat.findGreatest_le _).trans (Nat.le_succ _)

/-- The kernel `K_Λ(ξ, ·)` stays of order `Λᵐ` on a ball of radius `c₀ / Λ` around `ξ`, by the
gradient estimate of Proposition 3.4. -/
private theorem exists_le_K_of_mem_ball (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    ∃ cd c₀ : ℝ, 0 < cd ∧ 0 < c₀ ∧ c₀ < 1 ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∀ ξ : M,
      ∀ w ∈ Metric.ball ξ (c₀ / Λ), cd * Λ ^ finrank ℝ E / 2 ≤ S.K Λ ξ w := by
  have hloc := h.isLocalized hm
  obtain ⟨cd, Cd, hcd, hCd, hdiag⟩ := hloc.exists_diag_bounds
  obtain ⟨_, Ck, _, hCk, hk⟩ := hloc.exists_finrank_bounds
  obtain ⟨C₃, hC₃, h34⟩ := proposition34 (I := I) h hm
  set m := finrank ℝ E
  set C₂ := C₃ * √(Ck * Cd) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set c₀ := min (1 / 2) (cd / (2 * C₂))
  have hc₀0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀1 : c₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc₀C : c₀ * (2 * C₂) ≤ cd := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨cd, c₀, hcd, hc₀0, hc₀1, fun Λ hΛ ξ w hw ↦ ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hΛm : 0 < Λ ^ m := pow_pos hΛ0 m
  set f : M → ℝ := S.K Λ ξ
  have hfE : f ∈ S.E Λ := S.K_mem_E Λ ξ
  have hQ : ∫ x, f x ^ 2 ∂riemannianVolume I M = f ξ := S.integral_K_sq Λ ξ
  have hfξ : cd * Λ ^ m ≤ f ξ ∧ f ξ ≤ Cd * Λ ^ m := hdiag Λ hΛ ξ
  have hk0 : (0 : ℝ) < finrank ℝ (S.E Λ) := hloc.finrank_E_pos hΛ
  have hgrad : ∀ w, ‖mgradient I f w‖ ≤ C₂ * Λ ^ (m + 1) := by
    intro w
    refine (h34 Λ hΛ f hfE w).trans ?_
    rw [hQ]
    have h1 : √(finrank ℝ (S.E Λ)) * √(f ξ) ≤ √(Ck * Cd) * Λ ^ m := by
      rw [← Real.sqrt_mul hk0.le]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine (mul_le_mul (hk Λ hΛ).2 hfξ.2 ((mul_nonneg hcd.le hΛm.le).trans hfξ.1)
        (by positivity)).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₃.le hΛ0.le)
    refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
    rw [hC₂, pow_succ]
    ring
  have h1 := BL.abs_sub_le_of_norm_mgradient_le (I := I) (h.contMDiff_of_mem hfE) hgrad w ξ
  have h2 : C₂ * Λ ^ (m + 1) * dist w ξ ≤ C₂ * Λ ^ (m + 1) * (c₀ / Λ) :=
    mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hw).le (by positivity)
  have e : C₂ * Λ ^ (m + 1) * (c₀ / Λ) = c₀ * (2 * C₂) * Λ ^ m / 2 := by
    rw [pow_succ]
    field_simp
  have h3 := mul_le_mul_of_nonneg_right hc₀C hΛm.le
  have h4 := (abs_le.1 (h1.trans (h2.trans_eq e))).1
  linarith [hfξ.1]

/-- The necessity in Theorem 4.2: test the Carleson inequality on the kernels `K_Λ(ξ, ·)`. -/
private theorem ballCondition_of_isCarleson (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E)
    {μ : ℝ → Measure M}
    (hμ : IsCarleson (riemannianVolume I M) (fun L ↦ S.E (√L)) μ) :
    BallCondition (fun L ↦ S.E (√L)) μ 1 := by
  obtain ⟨C₀, hC₀, H⟩ := hμ
  have hloc := h.isLocalized hm
  obtain ⟨_, Cd, _, hCd, hdiag⟩ := hloc.exists_diag_bounds
  obtain ⟨_, Ck, _, hCk, hk⟩ := hloc.exists_finrank_bounds
  obtain ⟨cd, c₀, hcd, hc₀0, hc₀1, hK⟩ := exists_le_K_of_mem_ball h hm
  set m := finrank ℝ E
  refine (lemma44 h hm μ hc₀0 hc₀1).2
    ⟨4 * C₀ * Cd * Ck / cd ^ 2, by positivity, fun L hL ξ ↦ ?_⟩
  dsimp only
  have hL1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  set Λ := √L
  have hΛ0 : 0 < Λ := one_pos.trans_le hL1
  have hΛm : 0 < Λ ^ m := pow_pos hΛ0 m
  set f : M → ℝ := S.K Λ ξ
  have hfE : f ∈ S.E Λ := S.K_mem_E Λ ξ
  have hQ : ∫ x, f x ^ 2 ∂riemannianVolume I M = f ξ := S.integral_K_sq Λ ξ
  have hk0 : (0 : ℝ) < finrank ℝ (S.E Λ) := hloc.finrank_E_pos hL1
  set q := cd * Λ ^ m / 2 with hq
  have hq0 : 0 < q := by positivity
  have h1 : ENNReal.ofReal (q ^ 2) * μ L (Metric.ball ξ (c₀ / Λ)) ≤
      ENNReal.ofReal (C₀ * (Cd * Λ ^ m)) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_ball fun w hw ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq0.le (hK Λ hL1 ξ w hw) 2)).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ((H L hL f hfE).trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    exact hQ.trans_le (hdiag Λ hL1 ξ).2
  have h2 : μ L (Metric.ball ξ (c₀ / Λ)) ≤
      ENNReal.ofReal (C₀ * (Cd * Λ ^ m) / q ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hq0 2), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hq0 2)).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h1
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : C₀ * (Cd * Λ ^ m) / q ^ 2 = 4 * C₀ * Cd / cd ^ 2 / Λ ^ m := by
    rw [hq]
    field_simp
    ring
  have e' : 4 * C₀ * Cd * Ck / cd ^ 2 / finrank ℝ (S.E Λ) =
      4 * C₀ * Cd / cd ^ 2 * (Ck / finrank ℝ (S.E Λ)) := by ring
  rw [e, e', div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ hΛm hk0, one_mul]
  exact (hk Λ hL1).2

/-- Tonelli's theorem for the relation `dist z (g p) < r`: if the balls of radius `r` have measure
at most `b`, integrating over `z` costs at most the factor `b`. -/
private theorem lintegral_setLIntegral_dist_lt_le {X Y : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν] {g : Y → X} (hg : Measurable g)
    {G : Y → ℝ≥0∞} (hG : Measurable G) {r : ℝ} {b : ℝ≥0∞} (hμ : ∀ x, μ (Metric.ball x r) ≤ b) :
    ∫⁻ z, ∫⁻ p in {p | dist z (g p) < r}, G p ∂ν ∂μ ≤ b * ∫⁻ p, G p ∂ν := by
  set W : Set (X × Y) := {q | dist q.1 (g q.2) < r}
  have hW : MeasurableSet W :=
    measurableSet_lt (measurable_fst.dist (hg.comp measurable_snd)) measurable_const
  have hm : Measurable (W.indicator fun q ↦ G q.2) := (hG.comp measurable_snd).indicator hW
  have e1 : ∀ z, ∫⁻ p in {p | dist z (g p) < r}, G p ∂ν =
      ∫⁻ p, W.indicator (fun q ↦ G q.2) (z, p) ∂ν := fun z ↦ by
    rw [← lintegral_indicator (measurableSet_lt (measurable_const.dist hg) measurable_const)]
    rfl
  simp only [e1]
  rw [lintegral_lintegral_swap (f := fun z p ↦ W.indicator (fun q ↦ G q.2) (z, p))
    hm.aemeasurable, ← lintegral_const_mul _ hG]
  refine lintegral_mono fun p ↦ ?_
  have e2 : (fun z ↦ W.indicator (fun q ↦ G q.2) (z, p)) =
      (Metric.ball (g p) r).indicator fun _ ↦ G p := rfl
  rw [e2, lintegral_indicator_const measurableSet_ball, mul_comm]
  exact mul_le_mul_left (hμ (g p)) _

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The integral of `h²` over `J × B`, `J` an interval, as a lower integral. -/
private theorem ofReal_setIntegral_cylinder (F : Finset S.ι) (a : S.ι → ℝ) (s₀ s₁ : ℝ)
    (B : Set M) :
    ENNReal.ofReal (∫ s in Set.Ioo s₀ s₁, ∫ w in B, ext S F a s w ^ 2 ∂riemannianVolume I M) =
      ∫⁻ p, ENNReal.ofReal (ext S F a p.1 p.2 ^ 2)
        ∂(volume.restrict (Set.Ioo s₀ s₁)).prod ((riemannianVolume I M).restrict B) := by
  have hint : IntegrableOn (fun p : ℝ × M ↦ ext S F a p.1 p.2 ^ 2) (Set.Ioo s₀ s₁ ×ˢ B)
      (volume.prod (riemannianVolume I M)) :=
    (((continuous_ext S F a).pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self (Set.subset_univ B))
  rw [← setIntegral_prod _ hint, Measure.prod_restrict]
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun p ↦ sq_nonneg _)

/-- The sufficiency in Theorem 4.2: integrate (3.1) with respect to `μ_L`, exchange the integrals
and use Proposition 3.1. -/
private theorem isCarleson_of_ballCondition (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E)
    {μ : ℝ → Measure M} (hμ : BallCondition (fun L ↦ S.E (√L)) μ 1) :
    IsCarleson (riemannianVolume I M) (fun L ↦ S.E (√L)) μ := by
  obtain ⟨C₂, hC₂, H⟩ := hμ
  have hloc := h.isLocalized hm
  obtain ⟨ck, _, hck, -, hk⟩ := hloc.exists_finrank_bounds
  obtain ⟨C₁, hC₁, h31⟩ := exists_sq_le_cylinder (I := I) h hm one_pos
  set m := finrank ℝ E
  refine ⟨2 * Real.exp 2 * C₁ * C₂ / ck, by positivity, fun L hL f hf ↦ ?_⟩
  have hL1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have H' := H L hL
  set Λ := √L
  have hΛ0 : 0 < Λ := one_pos.trans_le hL1
  have hk0 : (0 : ℝ) < finrank ℝ (S.E Λ) := hloc.finrank_E_pos hL1
  set r := 1 / Λ
  have : IsLocallyFiniteMeasure (μ L) := ⟨fun x ↦ ⟨Metric.ball x r,
    Metric.ball_mem_nhds x (by positivity), (H' x).trans_lt ENNReal.ofReal_lt_top⟩⟩
  set u : ℝ → M → ℝ := harmonicExt S Λ f
  set ν := (volume.restrict (Set.Ioo (-r) r)).prod (riemannianVolume I M) with hν
  set G : ℝ × M → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (u p.1 p.2 ^ 2)
  have hGm : Measurable G := ((continuous_ext S _ _).pow 2).measurable.ennreal_ofReal
  have hpt : ∀ z, ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal (C₁ * Λ ^ (m + 1)) *
      ∫⁻ p in {p | dist z p.2 < r}, G p ∂ν := by
    intro z
    refine (ENNReal.ofReal_le_ofReal (h31 Λ hL1 f hf z)).trans_eq ?_
    have e : ν.restrict {p | dist z p.2 < r} = (volume.restrict (Set.Ioo (-r) r)).prod
        ((riemannianVolume I M).restrict (Metric.ball z r)) := by
      have e' : {p : ℝ × M | dist z p.2 < r} = Set.univ ×ˢ Metric.ball z r := by
        ext p
        simp [dist_comm]
      rw [hν, e', ← Measure.prod_restrict, Measure.restrict_univ]
    rw [ENNReal.ofReal_mul (by positivity), e]
    exact congrArg _ (ofReal_setIntegral_cylinder (I := I) _ _ _ _ _)
  set Q := ∫ x, f x ^ 2 ∂riemannianVolume I M
  have : 0 ≤ Q := integral_nonneg fun x ↦ sq_nonneg _
  set T := ∫ s in Set.Ioo (-r) r, ∫ w, u s w ^ 2 ∂riemannianVolume I M
  have hGν : ∫⁻ p, G p ∂ν = ENNReal.ofReal T := by
    have := ofReal_setIntegral_cylinder (I := I) (S := S) (S.idx Λ) (S.coef f) (-r) r Set.univ
    simp only [Measure.restrict_univ] at this
    exact this.symm
  have hT' : Λ * T ≤ 2 * Real.exp 2 * Q := by
    have := (proposition31 S hΛ0 one_pos hf).2
    rwa [show 2 * (1 : ℝ) * Real.exp (2 * 1) = 2 * Real.exp 2 by norm_num] at this
  have hT0 : 0 ≤ T := integral_nonneg fun s ↦ integral_nonneg fun w ↦ sq_nonneg _
  calc ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ L
      ≤ ∫⁻ z, ENNReal.ofReal (C₁ * Λ ^ (m + 1)) *
          ∫⁻ p in {p | dist z p.2 < r}, G p ∂ν ∂μ L := lintegral_mono hpt
    _ = ENNReal.ofReal (C₁ * Λ ^ (m + 1)) *
          ∫⁻ z, ∫⁻ p in {p | dist z p.2 < r}, G p ∂ν ∂μ L :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ * Λ ^ (m + 1)) *
          (ENNReal.ofReal (C₂ / finrank ℝ (S.E Λ)) * ENNReal.ofReal T) :=
        mul_le_mul_right ((lintegral_setLIntegral_dist_lt_le measurable_snd hGm H').trans_eq
          (by rw [hGν])) _
    _ = ENNReal.ofReal (C₁ * Λ ^ (m + 1) * (C₂ / finrank ℝ (S.E Λ) * T)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * Real.exp 2 * C₁ * C₂ / ck * Q) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Λ ^ m / finrank ℝ (S.E Λ) ≤ 1 / ck := by
          rw [div_le_div_iff₀ hk0 hck, one_mul, mul_comm]
          exact (hk Λ hL1).1
        have e : C₁ * Λ ^ (m + 1) * (C₂ / finrank ℝ (S.E Λ) * T) =
            C₁ * C₂ * (Λ ^ m / finrank ℝ (S.E Λ)) * (Λ * T) := by
          rw [pow_succ]
          ring
        rw [e]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hT'
          (mul_nonneg hΛ0.le hT0) (by positivity)).trans_eq (by ring)

/-- **Theorem 4.2.** The sequence `μ` is Carleson if and only if `μ_L(B(ξ, 1/√L)) ≤ C / k_L`. -/
theorem theorem42 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) :
    IsCarleson (riemannianVolume I M) (fun L ↦ S.E (√L)) μ ↔
      BallCondition (fun L ↦ S.E (√L)) μ 1 :=
  ⟨ballCondition_of_isCarleson h hm, isCarleson_of_ballCondition h hm⟩

/-- **Remark 4.3**: condition (4.1) in terms of the volume of the balls. -/
theorem remark43 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (μ : ℝ → Measure M) :
    BallCondition (fun L ↦ S.E (√L)) μ 1 ↔
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ξ : M, μ L (Metric.ball ξ (1 / √L)) ≤
        ENNReal.ofReal C * riemannianVolume I M (Metric.ball ξ (1 / √L)) := by
  have hloc := h.isLocalized hm
  obtain ⟨cv, hcv, hlow⟩ := hloc.exists_le_volume
  obtain ⟨Cv, hCv, hup⟩ := hloc.exists_volume_le
  obtain ⟨ck, Ck, hck, hCk, hk⟩ := hloc.exists_finrank_bounds
  set m := finrank ℝ E
  have hΛ : ∀ L : ℝ, 1 ≤ L → 1 ≤ √L ∧ 0 < 1 / √L ∧ 1 / √L ≤ 1 := fun L hL ↦ by
    have h1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
    have h0 : 0 < √L := one_pos.trans_le h1
    exact ⟨h1, by positivity, (div_le_one h0).2 h1⟩
  have hvol : ∀ (ξ : M) (r : ℝ), riemannianVolume I M (Metric.ball ξ r) =
      ENNReal.ofReal ((riemannianVolume I M).real (Metric.ball ξ r)) := fun ξ r ↦
    (ofReal_measureReal (measure_ne_top _ _)).symm
  constructor
  · rintro ⟨C, hC, H⟩
    refine ⟨C / (ck * cv), by positivity, fun L hL ξ ↦ (H L hL ξ).trans ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΛ L hL
    set Λ := √L
    have : 0 < Λ := one_pos.trans_le h1
    have : (0 : ℝ) < finrank ℝ (S.E Λ) := hloc.finrank_E_pos h1
    rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := hlow (1 / Λ) h2 h3 ξ
    have h5 := (hk Λ h1).1
    calc C / (finrank ℝ (S.E Λ) : ℝ) ≤ C / (ck * Λ ^ m) :=
          div_le_div_of_nonneg_left hC.le (by positivity) h5
      _ = C / (ck * cv) * (cv * (1 / Λ) ^ m) := by
          rw [div_pow, one_pow]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  · rintro ⟨C, hC, H⟩
    refine ⟨C * Cv * Ck, by positivity, fun L hL ξ ↦ (H L hL ξ).trans ?_⟩
    obtain ⟨h1, h2, -⟩ := hΛ L hL
    dsimp only
    set Λ := √L
    have : 0 < Λ := one_pos.trans_le h1
    have hk0 : (0 : ℝ) < finrank ℝ (S.E Λ) := hloc.finrank_E_pos h1
    rw [hvol, ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left (hup (1 / Λ) h2 ξ) hC.le).trans ?_
    rw [le_div_iff₀ hk0, div_pow, one_pow]
    refine (mul_le_mul_of_nonneg_left (hk Λ h1).2 (by positivity)).trans_eq ?_
    field_simp

/-- **Theorem 4.6 (Plancherel–Pólya).** `Z` is a finite union of uniformly separated families if and
only if `(1/k_L) ∑ |f(z_{Lj})|² ≤ C ∫ |f|²` for `f ∈ E_L`. -/
theorem theorem46 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (Z : BL.TriangularFamily M) :
    (∃ N : ℕ, IsFiniteUnionSeparated N Z) ↔
      BL.PlancherelPolya (riemannianVolume I M) (fun L ↦ S.E (√L)) Z := by
  have key := (h.isLocalized hm).theorem3 ⟨fun L ↦ Z.card (L ^ 2), fun L ↦ Z.pt (L ^ 2)⟩
  have hq : ∀ Λ : ℝ, 1 ≤ Λ → 1 ≤ Λ ^ 2 ∧ √(Λ ^ 2) = Λ := fun Λ hΛ ↦
    ⟨one_le_pow₀ hΛ, Real.sqrt_sq (by linarith)⟩
  have hs : ∀ L : ℝ, 1 ≤ L → ∃ Λ : ℝ, 1 ≤ Λ ∧ L = Λ ^ 2 := fun L hL ↦
    ⟨√L, Real.one_le_sqrt.2 hL, (Real.sq_sqrt (by linarith)).symm⟩
  constructor
  · rintro ⟨N, s, h0, H⟩
    obtain ⟨C, hC, K⟩ := key.1 ⟨N, s, h0, fun L hL ↦ by
      have := H (L ^ 2) (hq L hL).1
      rw [(hq L hL).2] at this
      exact this⟩
    refine ⟨C, hC, fun L hL ↦ ?_⟩
    obtain ⟨Λ, hΛ, rfl⟩ := hs L hL
    have e : ∀ F : Submodule ℝ (M → ℝ), F = S.E Λ → ∀ f ∈ F, (1 / (finrank ℝ F : ℝ)) *
        ∑ j, f (Z.pt (Λ ^ 2) j) ^ 2 ≤ C * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
      rintro F rfl
      exact K Λ hΛ
    exact e _ (congrArg S.E (hq Λ hΛ).2)
  · rintro ⟨C, hC, K⟩
    obtain ⟨N, s, h0, H⟩ := key.2 ⟨C, hC, fun L hL ↦ by
      have e : ∀ F : Submodule ℝ (M → ℝ), F = S.E L → (∀ f ∈ F, (1 / (finrank ℝ F : ℝ)) *
          ∑ j, f (Z.pt (L ^ 2) j) ^ 2 ≤ C * ∫ x, f x ^ 2 ∂riemannianVolume I M) →
          ∀ f ∈ S.E L, (1 / (finrank ℝ (S.E L) : ℝ)) *
          ∑ j, f (Z.pt (L ^ 2) j) ^ 2 ≤ C * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
        rintro F rfl h
        exact h
      exact e _ (congrArg S.E (hq L hL).2) (K (L ^ 2) (hq L hL).1)⟩
    refine ⟨N, s, h0, fun L hL ↦ ?_⟩
    obtain ⟨Λ, hΛ, rfl⟩ := hs L hL
    rw [(hq Λ hΛ).2]
    exact H Λ hΛ

/-- **Remark 4.7.** With the normalized kernels `K̃_L(·, z) = K_L(·, z) / ‖K_L(·, z)‖`, (4.2) says
that they are a Bessel sequence: `∑ |⟨f, K̃_L(·, z_{Lj})⟩|² ≤ C ‖f‖²`. -/
theorem remark47 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) (Z : BL.TriangularFamily M) :
    BL.PlancherelPolya (riemannianVolume I M) (fun L ↦ S.E (√L)) Z ↔
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E (√L),
        ∑ j, (∫ x, f x * (S.K (√L) (Z.pt L j) x /
          √(∫ y, S.K (√L) (Z.pt L j) y ^ 2 ∂riemannianVolume I M)) ∂riemannianVolume I M) ^ 2 ≤
          C * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  have hloc := h.isLocalized hm
  obtain ⟨cd, Cd, hcd, hCd, hdiag⟩ := hloc.exists_diag_bounds
  obtain ⟨ck, Ck, hck, hCk, hk⟩ := hloc.exists_finrank_bounds
  set m := finrank ℝ E
  have hterm : ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ, ∀ z : M,
      (∫ x, f x * (S.K Λ z x / √(∫ y, S.K Λ z y ^ 2 ∂riemannianVolume I M))
        ∂riemannianVolume I M) ^ 2 = f z ^ 2 / S.K Λ z z := by
    intro Λ hΛ f hf z
    have hK : 0 ≤ S.K Λ z z :=
      (mul_nonneg hcd.le (pow_nonneg (zero_le_one.trans hΛ) m)).trans (hdiag Λ hΛ z).1
    have e : (fun x ↦ f x * (S.K Λ z x / √(S.K Λ z z))) =
        fun x ↦ S.K Λ z x * f x / √(S.K Λ z z) := funext fun x ↦ by ring
    rw [S.integral_K_sq, e, integral_div, ← S.reproducing hf z, div_pow, Real.sq_sqrt hK]
  have hcomp : ∀ Λ : ℝ, 1 ≤ Λ → ∀ z : M, 0 < S.K Λ z z ∧ (0 : ℝ) < finrank ℝ (S.E Λ) ∧
      (finrank ℝ (S.E Λ) : ℝ) ≤ Ck / cd * S.K Λ z z ∧
      S.K Λ z z ≤ Cd / ck * finrank ℝ (S.E Λ) := by
    intro Λ hΛ z
    have hΛm : 0 < Λ ^ m := pow_pos (one_pos.trans_le hΛ) m
    refine ⟨(mul_pos hcd hΛm).trans_le (hdiag Λ hΛ z).1, hloc.finrank_E_pos hΛ, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hcd]
      refine (mul_le_mul_of_nonneg_right (hk Λ hΛ).2 hcd.le).trans ?_
      rw [mul_assoc, mul_comm (Λ ^ m)]
      exact mul_le_mul_of_nonneg_left (hdiag Λ hΛ z).1 hCk.le
    · rw [div_mul_eq_mul_div, le_div_iff₀ hck]
      refine (mul_le_mul_of_nonneg_right (hdiag Λ hΛ z).2 hck.le).trans ?_
      rw [mul_assoc, mul_comm (Λ ^ m)]
      exact mul_le_mul_of_nonneg_left (hk Λ hΛ).1 hCd.le
  have hΛ : ∀ L : ℝ, 1 ≤ L → 1 ≤ √L := fun L hL ↦ Real.one_le_sqrt.2 hL
  constructor
  · rintro ⟨C, hC, H⟩
    refine ⟨Ck / cd * C, by positivity, fun L hL f hf ↦ ?_⟩
    have H' := H L hL f hf
    dsimp only at H'
    have hL1 := hΛ L hL
    set Λ := √L
    have h1 : ∀ j, f (Z.pt L j) ^ 2 / S.K Λ (Z.pt L j) (Z.pt L j) ≤
        Ck / cd * (1 / (finrank ℝ (S.E Λ) : ℝ) * f (Z.pt L j) ^ 2) := by
      intro j
      obtain ⟨hK, hk0, h2, -⟩ := hcomp Λ hL1 (Z.pt L j)
      rw [one_div_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hK hk0]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)
    rw [Finset.sum_congr rfl fun j _ ↦ hterm Λ hL1 f hf (Z.pt L j)]
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left H' (by positivity)
  · rintro ⟨C, hC, H⟩
    refine ⟨Cd / ck * C, by positivity, fun L hL f hf ↦ ?_⟩
    dsimp only at hf ⊢
    have H' := H L hL f hf
    have hL1 := hΛ L hL
    set Λ := √L
    rw [Finset.sum_congr rfl fun j _ ↦ hterm Λ hL1 f hf (Z.pt L j)] at H'
    have h1 : ∀ j, 1 / (finrank ℝ (S.E Λ) : ℝ) * f (Z.pt L j) ^ 2 ≤
        Cd / ck * (f (Z.pt L j) ^ 2 / S.K Λ (Z.pt L j) (Z.pt L j)) := by
      intro j
      obtain ⟨hK, hk0, -, h2⟩ := hcomp Λ hL1 (Z.pt L j)
      rw [one_div_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hk0 hK]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left H' (by positivity)

end CLS
