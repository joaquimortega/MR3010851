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

/-- The point `θ` of the circle, `θ` real, is `e^{iθ}`. -/
private theorem coe_toCircle_coe (x : ℝ) :
    (AddCircle.toCircle (x : AddCircle (2 * Real.pi)) : ℂ) = Complex.exp (x * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]

/-- Adding `π` changes `z` into `-z`. -/
private theorem coe_toCircle_add_pi (θ : AddCircle (2 * Real.pi)) :
    (AddCircle.toCircle (θ + (Real.pi : AddCircle (2 * Real.pi))) : ℂ) =
      -(AddCircle.toCircle θ : ℂ) := by
  rw [AddCircle.toCircle_add, Circle.coe_mul, coe_toCircle_coe, Complex.exp_pi_mul_I, mul_neg,
    mul_one]

/-- **Remark 5.12**, first part: for `p(z) = a z^n + b z̄^n` on the circle,
`∫ |p|^q = 2 ∫_{A} |p|^q`, where `A` is the lower half circle. The paper has `q = 1` and `q = 2`. -/
theorem remark512_integral (n q : ℕ) (a b : ℂ) :
    ∫ θ : AddCircle (2 * Real.pi), ‖a * (AddCircle.toCircle θ : ℂ) ^ n +
        b * (starRingEnd ℂ (AddCircle.toCircle θ : ℂ)) ^ n‖ ^ q =
      2 * ∫ θ in lowerHalfCircle, ‖a * (AddCircle.toCircle θ : ℂ) ^ n +
        b * (starRingEnd ℂ (AddCircle.toCircle θ : ℂ)) ^ n‖ ^ q := by
  set g : AddCircle (2 * Real.pi) → ℝ := fun θ ↦
    ‖a * (AddCircle.toCircle θ : ℂ) ^ n +
      b * (starRingEnd ℂ (AddCircle.toCircle θ : ℂ)) ^ n‖ ^ q with hg
  have hzc : Continuous fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  have hgc : Continuous g :=
    (((continuous_const.mul (hzc.pow n)).add
      (continuous_const.mul ((Complex.continuous_conj.comp hzc).pow n))).norm).pow q
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hper : ∀ θ, g (θ + (Real.pi : AddCircle (2 * Real.pi))) = g θ := by
    intro θ
    simp only [hg, coe_toCircle_add_pi, map_neg]
    rw [neg_pow, neg_pow (starRingEnd ℂ (AddCircle.toCircle θ : ℂ)), mul_left_comm a,
      mul_left_comm b, ← mul_add, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  set U : Set (AddCircle (2 * Real.pi)) := {θ | 0 < (AddCircle.toCircle θ : ℂ).im} with hU
  have hUm : MeasurableSet U :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp hzc)).measurableSet
  have hLm : MeasurableSet lowerHalfCircle :=
    (isOpen_lt (Complex.continuous_im.comp hzc) continuous_const).measurableSet
  have hmem : ∀ θ, θ + (Real.pi : AddCircle (2 * Real.pi)) ∈ U ↔ θ ∈ lowerHalfCircle := by
    intro θ
    simp only [hU, lowerHalfCircle, Set.mem_ofPred_eq, coe_toCircle_add_pi, Complex.neg_im,
      neg_pos]
  have hLU : ∫ θ in lowerHalfCircle, g θ = ∫ θ in U, g θ := by
    rw [← integral_indicator hLm, ← integral_indicator hUm,
      ← integral_add_right_eq_self (U.indicator g) (Real.pi : AddCircle (2 * Real.pi))]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    by_cases h : θ ∈ lowerHalfCircle
    · dsimp only
      rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem θ).2 h), hper]
    · dsimp only
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem θ).1 h)]
  have hnull : volume (lowerHalfCircle ∪ U)ᶜ = 0 := by
    refine measure_mono_null (t := {0, (Real.pi : AddCircle (2 * Real.pi))}) (fun θ hθ ↦ ?_)
      ((Set.toFinite _).measure_zero _)
    simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, lowerHalfCircle, hU,
      Set.mem_ofPred_eq, not_lt] at hθ
    have him : (AddCircle.toCircle θ : ℂ).im = 0 := le_antisymm hθ.2 hθ.1
    have hre : (AddCircle.toCircle θ : ℂ).re * (AddCircle.toCircle θ : ℂ).re = 1 := by
      have h1 := Circle.normSq_coe (AddCircle.toCircle θ)
      rwa [Complex.normSq_apply, him, mul_zero, add_zero] at h1
    have hinj := AddCircle.injective_toCircle (T := 2 * Real.pi) Real.two_pi_pos.ne'
    rcases mul_self_eq_one_iff.1 hre with h1 | h1
    · refine Or.inl (hinj (Circle.ext ?_))
      rw [AddCircle.toCircle_zero, Circle.coe_one]
      exact Complex.ext h1 him
    · refine Or.inr (hinj (Circle.ext ?_))
      rw [coe_toCircle_coe, Complex.exp_pi_mul_I]
      exact Complex.ext (by simpa using h1) (by simpa using him)
  have hdisj : Disjoint lowerHalfCircle U :=
    Set.disjoint_left.2 fun θ h1 h2 ↦ lt_asymm (show (AddCircle.toCircle θ : ℂ).im < 0 from h1) h2
  have hsum : ∫ θ, g θ = (∫ θ in lowerHalfCircle, g θ) + ∫ θ in U, g θ := by
    rw [← setIntegral_union hdisj hUm hgi.integrableOn hgi.integrableOn, ← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 hnull).symm
  change ∫ θ, g θ = 2 * ∫ θ in lowerHalfCircle, g θ
  linarith

/-- **Remark 5.12**, second part: the sequence `A_L = A` is not relatively dense. -/
theorem remark512_not_isRelativelyDense :
    ¬ IsRelativelyDense (volume : Measure (AddCircle (2 * Real.pi))) fun _ ↦ lowerHalfCircle := by
  rintro ⟨r, hr, ρ, hρ, h⟩
  have hL : (1 : ℝ) ≤ (r + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h1 := h _ hL ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
  have hempty : lowerHalfCircle ∩ Metric.ball ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
      (r / √((r + 1) ^ 2)) = ∅ := by
    rw [Real.sqrt_sq (by linarith)]
    refine Set.eq_empty_of_forall_notMem fun θ ⟨hθ, hb⟩ ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [Metric.mem_ball, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hb
    set k := round ((2 * Real.pi)⁻¹ * (x - Real.pi / 2))
    set y := x - Real.pi / 2 - k * (2 * Real.pi) with hy
    have hr1 : r / (r + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hπ := Real.pi_gt_three
    have hy1 := abs_lt.1 (hb.trans (hr1.trans (show (1 : ℝ) < Real.pi / 2 by linarith)))
    have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨hy1.1, hy1.2⟩
    have him : (AddCircle.toCircle (x : AddCircle (2 * Real.pi)) : ℂ).im = Real.cos y := by
      rw [coe_toCircle_coe, Complex.exp_ofReal_mul_I_im,
        show x = y + Real.pi / 2 + k * (2 * Real.pi) by rw [hy]; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
    have h2 : (AddCircle.toCircle (x : AddCircle (2 * Real.pi)) : ℂ).im < 0 := hθ
    linarith
  rw [hempty, measureReal_empty, zero_div] at h1
  exact hρ.not_ge h1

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
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun L hL u hu v hv ↦ ?_⟩
  have e : ∀ x, ‖(u x + v x * Complex.I : ℂ)‖ ^ 2 = u x ^ 2 + v x ^ 2 := fun x ↦ by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hi : ∀ f ∈ E L, ∀ ν : Measure M, IsFiniteMeasure ν → Integrable (fun x ↦ f x ^ 2) ν :=
    fun f hf ν _ ↦ BL.integrable_of_continuous_compact ((hE L hL f hf).pow 2)
  simp only [e]
  rw [integral_add (hi u hu V inferInstance) (hi v hv V inferInstance),
    integral_add (hi u hu _ inferInstance) (hi v hv _ inferInstance), mul_add]
  exact add_le_add (h L hL u hu) (h L hL v hv)

/-- The Carleson inequality for the functions `u + iv`, `u, v ∈ E_L`. -/
theorem IsCarleson.complex (hE : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ E L, Continuous f) {μ : ℝ → Measure M}
    (h : IsCarleson V E μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u ∈ E L, ∀ v ∈ E L,
      ∫⁻ x, ENNReal.ofReal (‖(u x + v x * Complex.I : ℂ)‖ ^ 2) ∂μ L ≤
        ENNReal.ofReal (C * ∫ x, ‖(u x + v x * Complex.I : ℂ)‖ ^ 2 ∂V) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun L hL u hu v hv ↦ ?_⟩
  have e : ∀ x, ‖(u x + v x * Complex.I : ℂ)‖ ^ 2 = u x ^ 2 + v x ^ 2 := fun x ↦ by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hi : ∀ f ∈ E L, Integrable (fun x ↦ f x ^ 2) V :=
    fun f hf ↦ BL.integrable_of_continuous_compact ((hE L hL f hf).pow 2)
  have h0 : ∀ f : M → ℝ, 0 ≤ C * ∫ x, f x ^ 2 ∂V := fun f ↦
    mul_nonneg hC.le (integral_nonneg fun x ↦ sq_nonneg _)
  simp only [e, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left ((hE L hL u hu).measurable.pow_const 2).ennreal_ofReal,
    integral_add (hi u hu) (hi v hv), mul_add, ENNReal.ofReal_add (h0 u) (h0 v)]
  exact add_le_add (h L hL u hu) (h L hL v hv)

end Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {S : BL.SpectralSystem M (riemannianVolume I M)}

include I in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A Riemannian manifold with a distance (finite) is connected. -/
theorem preconnectedSpace_of_isRiemannianManifold : PreconnectedSpace M := by
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ ↦ ?_⟩
  have h : Manifold.riemannianEDist I x y < ⊤ := by
    rw [← IsRiemannianManifold.out]
    exact edist_lt_top x y
  obtain ⟨γ, h0, h1, hγ, -⟩ := Manifold.exists_lt_of_riemannianEDist_lt h
  exact ⟨γ '' Set.Icc 0 1, Set.subset_univ _, ⟨0, by simp, h0⟩, ⟨1, by simp, h1⟩,
    isPreconnected_Icc.image γ hγ.continuousOn⟩

/-- The constant `σ_m / (2π)^m` of Section 2, `σ_m = 2 π^{m/2} / (m Γ(m/2))`. -/
noncomputable def weylConstant (m : ℕ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) / (m * Real.Gamma ((m : ℝ) / 2)) / (2 * Real.pi) ^ m

/-- The constant of the local Weyl law of the vendored layer is `weylConstant m`. -/
theorem weylConstant_eq {m : ℕ} (hm : 1 ≤ m) :
    weylConstant m = (4 * Real.pi) ^ (-(m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hΓ : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4 : (4 * Real.pi) ^ (-(m : ℝ) / 2) =
      (2 ^ m)⁻¹ * (Real.pi ^ ((m : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hπ.le, mul_inv,
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hpow : Real.pi ^ m = Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_add hπ, add_halves, Real.rpow_natCast]
  have hp : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hπ _).ne'
  rw [weylConstant, h4, Real.Gamma_add_one (by positivity), mul_pow, hpow]
  field_simp

omit [IsRiemannianManifold I M] [Nonempty M] in
/-- **Section 2, (2)**, with the error `o(L^{m/2})`:
`K_L(z, z) = σ_m (2π)^{-m} L^{m/2} + o(L^{m/2})` uniformly in `z`. -/
theorem kernel_diag_asymptotic (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
      |S.K (√L) z z - weylConstant (finrank ℝ E) * √L ^ finrank ℝ E| ≤ η * √L ^ finrank ℝ E := by
  obtain ⟨Λ₀, _, hw⟩ := h.weyl hm hη
  refine ⟨max 1 (Λ₀ ^ 2), le_max_left _ _, fun L hL z ↦ ?_⟩
  rw [weylConstant_eq hm]
  exact hw _ (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hL)) z

omit [IsRiemannianManifold I M] [Nonempty M] in
/-- **Section 2, (3)**, with the error `o(L^{m/2})`:
`k_L = vol(M) σ_m (2π)^{-m} L^{m/2} + o(L^{m/2})`. -/
theorem tendsto_finrank (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (S.E (√L)) : ℝ) / √L ^ finrank ℝ E) atTop
      (𝓝 ((riemannianVolume I M).real Set.univ * weylConstant (finrank ℝ E))) := by
  have hw : ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
      |S.K L z z - weylConstant (finrank ℝ E) * L ^ finrank ℝ E| ≤ η * L ^ finrank ℝ E := by
    rw [weylConstant_eq hm]
    exact fun η hη ↦ h.weyl hm hη
  rw [mul_comm]
  exact (BL.SpectralSystem.IsLocalized.tendsto_finrank (S := S) hw).comp
    Real.tendsto_sqrt_atTop

/-- **Remark 5.5**, corrected. A sequence is relatively dense if and only if it satisfies the
condition for `L ≥ L₀` and the sets `A_L`, `1 ≤ L < L₀`, have measure bounded below. -/
theorem remark55 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    {L₀ : ℝ} (hL₀ : 1 ≤ L₀) :
    IsRelativelyDense (riemannianVolume I M) A ↔
      (∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
        ρ ≤ (riemannianVolume I M).real (A L ∩ Metric.ball z (r / √L)) /
          (riemannianVolume I M).real (Metric.ball z (r / √L))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℝ, 1 ≤ L → L < L₀ → δ ≤ (riemannianVolume I M).real (A L) := by
  have hS := h.isLocalized hm
  obtain ⟨c, hc, hlow⟩ := hS.exists_le_volume
  have hL₀0 : 0 < √L₀ := Real.sqrt_pos.2 (one_pos.trans_le hL₀)
  have hsqrt : ∀ L : ℝ, 1 ≤ L → 1 ≤ √L := fun L hL ↦ Real.one_le_sqrt.2 hL
  constructor
  · rintro ⟨r, hr, ρ, hρ, hd⟩
    refine ⟨⟨r, hr, ρ, hρ, fun L hL z ↦ hd L (hL₀.trans hL) z⟩, ?_⟩
    have hmin₀ : 0 < min (r / √L₀) 1 := lt_min (div_pos hr hL₀0) one_pos
    refine ⟨ρ * (c * min (r / √L₀) 1 ^ finrank ℝ E),
      mul_pos hρ (mul_pos hc (pow_pos hmin₀ _)), fun L hL hLL ↦ ?_⟩
    have hL0 : 0 < √L := one_pos.trans_le (hsqrt L hL)
    obtain ⟨z⟩ := ‹Nonempty M›
    have hmin : min (r / √L₀) 1 ≤ min (r / √L) 1 :=
      min_le_min (div_le_div_of_nonneg_left hr.le hL0 (Real.sqrt_le_sqrt hLL.le)) le_rfl
    have hm1 : 0 < min (r / √L) 1 := lt_min (div_pos hr hL0) one_pos
    have h1 : c * min (r / √L₀) 1 ^ finrank ℝ E ≤
        (riemannianVolume I M).real (Metric.ball z (r / √L)) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin₀.le hmin _) hc.le).trans
        ((hlow _ hm1 (min_le_right _ _) z).trans
          (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))
    have h2 := (le_div_iff₀ (volume_ball_pos hS z (div_pos hr hL0))).1 (hd L hL z)
    exact (mul_le_mul_of_nonneg_left h1 hρ.le).trans
      (h2.trans (measureReal_mono Set.inter_subset_left))
  · rintro ⟨⟨r, hr, ρ, hρ, hd⟩, δ, hδ, hsmall⟩
    obtain ⟨C, hC, hup⟩ := hS.exists_volume_le
    set R := max r ((Metric.diam (Set.univ : Set M) + 1) * √L₀)
    have hrR : r ≤ R := le_max_left _ _
    have hR0 : 0 < R := hr.trans_le hrR
    have hV : 0 < (riemannianVolume I M).real Set.univ := hS.measure_univ_pos
    have hr1 : 0 < min r 1 := lt_min hr one_pos
    set ρ₁ := ρ * (c * min r 1 ^ finrank ℝ E / (C * R ^ finrank ℝ E)) with hρ₁
    have hρ₁0 : 0 < ρ₁ := mul_pos hρ (div_pos (mul_pos hc (pow_pos hr1 _))
      (mul_pos hC (pow_pos hR0 _)))
    refine ⟨R, hR0, min ρ₁ (δ / (riemannianVolume I M).real Set.univ),
      lt_min hρ₁0 (div_pos hδ hV), fun L hL z ↦ ?_⟩
    have hL1 := hsqrt L hL
    have hL0 : 0 < √L := one_pos.trans_le hL1
    rcases le_or_gt L₀ L with hge | hlt
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (volume_ball_pos hS z (div_pos hR0 hL0))]
      have h1 := (le_div_iff₀ (volume_ball_pos hS z (div_pos hr hL0))).1 (hd L hge z)
      have hmin : min r 1 / √L ≤ min (r / √L) 1 :=
        le_min (div_le_div_of_nonneg_right (min_le_left _ _) hL0.le)
          ((div_le_one hL0).2 ((min_le_right _ _).trans hL1))
      have h2 : c * (min r 1 / √L) ^ finrank ℝ E ≤
          (riemannianVolume I M).real (Metric.ball z (r / √L)) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmin _) hc.le).trans
          ((hlow _ (lt_min (div_pos hr hL0) one_pos) (min_le_right _ _) z).trans
            (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))
      have h3 := hup (R / √L) (div_pos hR0 hL0) z
      have h4 : ρ₁ * (riemannianVolume I M).real (Metric.ball z (R / √L)) ≤
          ρ * (riemannianVolume I M).real (Metric.ball z (r / √L)) := by
        refine (mul_le_mul_of_nonneg_left h3 hρ₁0.le).trans ?_
        have e : ρ₁ * (C * (R / √L) ^ finrank ℝ E) = ρ * (c * (min r 1 / √L) ^ finrank ℝ E) := by
          rw [hρ₁, div_pow, div_pow]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left h2 hρ.le
      exact h4.trans (h1.trans (measureReal_mono
        (Set.inter_subset_inter_right _ (Metric.ball_subset_ball
          (div_le_div_of_nonneg_right hrR hL0.le)))))
    · refine (min_le_right _ _).trans ?_
      have hball : Metric.ball z (R / √L) = Set.univ := by
        refine Set.eq_univ_of_forall fun w ↦ ?_
        have h1 : dist w z ≤ Metric.diam (Set.univ : Set M) :=
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
        have h2 : Metric.diam (Set.univ : Set M) + 1 ≤ R / √L := by
          rw [le_div_iff₀ hL0]
          exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlt.le)
            (by positivity)).trans (le_max_right _ _)
        exact Metric.mem_ball.2 (by linarith)
      rw [hball, Set.inter_univ]
      exact div_le_div_of_nonneg_right (hsmall L hL hlt) hV.le

/-- **Theorem 5.6** for the values of `L` in a set `T ⊆ [1, ∞)`, for example the integers or
`[L₀, ∞)`. -/
theorem theorem56_on (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {T : Set ℝ} (hT : ∀ L ∈ T, 1 ≤ L)
    {A : ℝ → Set M} (hA : ∀ L, MeasurableSet (A L)) :
    (∃ C : ℝ, 0 < C ∧ ∀ L ∈ T, ∀ f ∈ S.E (√L), ∫ x, f x ^ 2 ∂riemannianVolume I M ≤
        C * ∫ x in A L, f x ^ 2 ∂riemannianVolume I M) ↔
      ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ L ∈ T, ∀ z : M,
        ρ ≤ (riemannianVolume I M).real (A L ∩ Metric.ball z (r / √L)) /
          (riemannianVolume I M).real (Metric.ball z (r / √L)) := by
  classical
  set A' : ℝ → Set M := fun L ↦ if L ∈ T then A L else Set.univ with hA'
  have hA'm : ∀ L, MeasurableSet (A' L) := fun L ↦ by
    simp only [hA']
    split_ifs
    exacts [hA L, MeasurableSet.univ]
  have hin : ∀ L ∈ T, A' L = A L := fun L hL ↦ by simp [hA', hL]
  have hout : ∀ L ∉ T, A' L = Set.univ := fun L hL ↦ by simp [hA', hL]
  have h56 := theorem56 h hm hA'm
  have hS := h.isLocalized hm
  constructor
  · rintro ⟨C, _, hLS⟩
    have : IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A' := by
      refine ⟨max C 1, lt_max_of_lt_right one_pos, fun L _ f hf ↦ ?_⟩
      have h0 : ∀ s : Set M, 0 ≤ ∫ x in s, f x ^ 2 ∂riemannianVolume I M := fun s ↦
        integral_nonneg fun x ↦ sq_nonneg _
      by_cases hT' : L ∈ T
      · rw [hin L hT']
        exact (hLS L hT' f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _))
      · rw [hout L hT', setIntegral_univ]
        exact le_mul_of_one_le_left (integral_nonneg fun x ↦ sq_nonneg _) (le_max_right _ _)
    obtain ⟨r, hr, ρ, hρ, hd⟩ := h56.1 this
    exact ⟨r, hr, ρ, hρ, fun L hL z ↦ hin L hL ▸ hd L (hT L hL) z⟩
  · rintro ⟨r, hr, ρ, hρ, hd⟩
    have : IsRelativelyDense (riemannianVolume I M) A' := by
      refine ⟨r, hr, min ρ 1, lt_min hρ one_pos, fun L hL z ↦ ?_⟩
      by_cases hT' : L ∈ T
      · rw [hin L hT']
        exact (min_le_left _ _).trans (hd L hT' z)
      · have hpos := volume_ball_pos hS z
          (div_pos hr (Real.sqrt_pos.2 (one_pos.trans_le hL)))
        rw [hout L hT', Set.univ_inter, div_self hpos.ne']
        exact min_le_right _ _
    obtain ⟨C, hC, hLS⟩ := h56.2 this
    exact ⟨C, hC, fun L hL f hf ↦ hin L hL ▸ hLS L (hT L hL) f hf⟩

/-- The example after Remark 5.5: the complement of the balls `B(z_{Lj}, s / (10 √L))`, where `s` is
the separation constant of the family, is relatively dense. The condition `s ≤ diam M` is necessary
only if for some `L` there is one point. (Then `s` can be so large that `A_L` is empty.) -/
theorem isRelativelyDense_compl_balls (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {s : ℝ}
    (hs : 0 < s) (hsd : s ≤ Metric.diam (Set.univ : Set M)) {Z : BL.TriangularFamily M}
    (hZ : ∀ L : ℝ, 1 ≤ L → ∀ j k, j ≠ k → s / √L ≤ dist (Z.pt L j) (Z.pt L k)) :
    IsRelativelyDense (riemannianVolume I M)
      fun L ↦ (⋃ j, Metric.ball (Z.pt L j) (s / (10 * √L)))ᶜ := by
  have : PreconnectedSpace M := preconnectedSpace_of_isRiemannianManifold (I := I)
  have hS := h.isLocalized hm
  obtain ⟨c, hc, hlow⟩ := hS.exists_le_volume
  obtain ⟨C, hC, hup⟩ := hS.exists_volume_le
  set R := max (s / 10) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have : 0 < R := one_pos.trans_le hR1
  refine ⟨s, hs, c / (C * (10 * R) ^ finrank ℝ E),
    div_pos hc (mul_pos hC (pow_pos (by positivity) _)), fun L hL z ↦ ?_⟩
  have hL1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have hL0 : 0 < √L := one_pos.trans_le hL1
  set σ := s / √L with hσ
  have hσ0 : 0 < σ := div_pos hs hL0
  have hσs : σ ≤ s := div_le_self hs.le hL1
  have hsmall : s / (10 * √L) = σ / 10 := by
    rw [hσ]
    field_simp
  simp only [hsmall]
  set A := (⋃ j, Metric.ball (Z.pt L j) (σ / 10))ᶜ with hA
  -- a ball of radius `σ / 10` inside `A ∩ B(z, σ)`
  have key : ∃ y : M, Metric.ball y (σ / 10) ⊆ A ∩ Metric.ball z σ := by
    by_cases hfar : ∀ j, σ / 5 ≤ dist z (Z.pt L j)
    · refine ⟨z, fun w hw ↦ ⟨?_, Metric.ball_subset_ball (by linarith) hw⟩⟩
      rw [hA, Set.mem_compl_iff, Set.mem_iUnion]
      rintro ⟨j, hj⟩
      rw [Metric.mem_ball] at hw hj
      have h1 := dist_triangle_left z (Z.pt L j) w
      linarith [hfar j]
    · push Not at hfar
      obtain ⟨j, hj⟩ := hfar
      set p := Z.pt L j with hp
      have hfar' : ∃ w : M, 3 * σ / 10 ≤ dist w p := by
        by_contra hcon
        push Not at hcon
        have h1 : Metric.diam (Set.univ : Set M) ≤ 3 * σ / 5 := by
          refine Metric.diam_le_of_forall_dist_le (by positivity) fun a _ b _ ↦ ?_
          have h2 := dist_triangle_right a b p
          linarith [hcon a, hcon b]
        linarith
      obtain ⟨w, hw⟩ := hfar'
      have hcont : Continuous fun x : M ↦ dist x p := continuous_id.dist continuous_const
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ p)
        (Set.mem_univ w) hcont.continuousOn
        (show 3 * σ / 10 ∈ Set.Icc (dist p p) (dist w p) from
          ⟨by rw [dist_self]; positivity, hw⟩)
      dsimp only at hy
      refine ⟨y, fun x hx ↦ ?_⟩
      rw [Metric.mem_ball] at hx
      constructor
      · rw [hA, Set.mem_compl_iff, Set.mem_iUnion]
        rintro ⟨k, hk⟩
        rw [Metric.mem_ball] at hk
        rcases eq_or_ne k j with rfl | hkj
        · have h1 := dist_triangle_left y p x
          rw [← hp] at hk
          linarith
        · have h1 := hZ L hL k j hkj
          rw [← hσ, ← hp] at h1
          have h2 := dist_triangle4 (Z.pt L k) x y p
          rw [dist_comm (Z.pt L k) x] at h2
          linarith
      · rw [Metric.mem_ball]
        have h1 := dist_triangle4 x y p z
        rw [dist_comm p z] at h1
        linarith
  obtain ⟨y, hy⟩ := key
  have hpos := volume_ball_pos hS z hσ0
  rw [le_div_iff₀ hpos]
  refine le_trans ?_ (measureReal_mono hy)
  have hmin : σ / (10 * R) ≤ min (σ / 10) 1 := by
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_left hσ0.le (by norm_num) (by linarith)
    · rw [div_le_one (by positivity)]
      have : s / 10 ≤ R := le_max_left _ _
      linarith
  have h1 : c * (σ / (10 * R)) ^ finrank ℝ E ≤
      (riemannianVolume I M).real (Metric.ball y (σ / 10)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmin _) hc.le).trans
      ((hlow _ (lt_min (by positivity) one_pos) (min_le_right _ _) y).trans
        (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))
  refine (mul_le_mul_of_nonneg_left (hup σ hσ0 z)
    (div_nonneg hc.le (mul_nonneg hC.le (by positivity)))).trans (le_of_eq_of_le ?_ h1)
  rw [div_pow]
  field_simp
  rw [← mul_pow, ← mul_pow, show 10 * R * √L * (σ / (10 * R)) = s by rw [hσ]; field_simp]

end CLS
