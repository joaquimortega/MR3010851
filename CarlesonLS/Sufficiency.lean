/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BlowUp
public import CarlesonLS.Necessity

/-!
# Relatively dense sequences are Logvinenko–Sereda (Proposition 5.11 and Theorem 5.6)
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

local notation "vol" => riemannianVolume I M

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- Two balls of the same radius `ρ ≤ r` have comparable volumes. -/
theorem exists_volume_ball_le_mul (h : S.IsLocalized (finrank ℝ E)) (r : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ z w : M,
      (riemannianVolume I M).real (Metric.ball w ρ) ≤
        D * (riemannianVolume I M).real (Metric.ball z ρ) := by
  obtain ⟨C, hC, hup⟩ := h.exists_volume_le
  obtain ⟨c, hc, hlow⟩ := h.exists_le_volume
  set R := max r 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := one_pos.trans_le hR1
  refine ⟨C * R ^ finrank ℝ E / c, by positivity, fun ρ hρ hρr z w ↦ ?_⟩
  have hmin : ρ / R ≤ min ρ 1 := le_min (div_le_self hρ.le hR1)
    ((div_le_one hR0).2 (hρr.trans (le_max_left _ _)))
  have h1 : c * (ρ / R) ^ finrank ℝ E ≤ (riemannianVolume I M).real (Metric.ball z ρ) :=
    calc c * (ρ / R) ^ finrank ℝ E ≤ c * min ρ 1 ^ finrank ℝ E :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmin _) hc.le
      _ ≤ (riemannianVolume I M).real (Metric.ball z (min ρ 1)) :=
          hlow _ (lt_min hρ one_pos) (min_le_right _ _) z
      _ ≤ _ := measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))
  refine (hup ρ hρ w).trans ?_
  have e : C * ρ ^ finrank ℝ E =
      C * R ^ finrank ℝ E / c * (c * (ρ / R) ^ finrank ℝ E) := by
    rw [div_pow]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- Balls of positive radius have positive volume. -/
theorem volume_ball_pos (h : S.IsLocalized (finrank ℝ E)) (z : M) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (riemannianVolume I M).real (Metric.ball z ρ) := by
  obtain ⟨c, hc, hlow⟩ := h.exists_le_volume
  have h1 := hlow _ (lt_min hρ one_pos) (min_le_right _ _) z
  have h2 : 0 < c * min ρ 1 ^ finrank ℝ E := mul_pos hc (pow_pos (lt_min hρ one_pos) _)
  exact h2.trans_le (h1.trans (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))

section Average

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- The integral over a ball is a measurable function of the centre. -/
private theorem stronglyMeasurable_setIntegral_ball {F : X → ℝ} (hF : StronglyMeasurable F)
    (ρ : ℝ) : StronglyMeasurable fun z ↦ ∫ w in Metric.ball z ρ, F w ∂ν := by
  have hS : MeasurableSet {p : X × X | dist p.2 p.1 < ρ} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have h := ((hF.comp_measurable measurable_snd).indicator hS).integral_prod_right' (ν := ν)
  have e : (fun z ↦ ∫ w in Metric.ball z ρ, F w ∂ν) =
      fun z ↦ ∫ w, {p : X × X | dist p.2 p.1 < ρ}.indicator (F ∘ Prod.snd) (z, w) ∂ν := by
    funext z
    rw [← integral_indicator measurableSet_ball]
    rfl
  rw [e]
  exact h

/-- The volume of a ball is a measurable function of the centre. -/
private theorem measurable_measureReal_ball (ρ : ℝ) :
    Measurable fun z ↦ ν.real (Metric.ball z ρ) := by
  have h := (stronglyMeasurable_setIntegral_ball (ν := ν) (F := fun _ : X ↦ (1 : ℝ))
    stronglyMeasurable_const ρ).measurable
  simpa using h

/-- Averaging over balls does not increase the integral of a nonnegative function too much. -/
private theorem integral_average_ball_le {F : X → ℝ} (hF : StronglyMeasurable F)
    (hFi : Integrable F ν) (hF0 : ∀ x, 0 ≤ F x) {ρ D c : ℝ} (hc : 0 < c)
    (hlow : ∀ z : X, c ≤ ν.real (Metric.ball z ρ))
    (hcomp : ∀ z w : X, ν.real (Metric.ball w ρ) ≤ D * ν.real (Metric.ball z ρ)) :
    Integrable (fun z ↦ (ν.real (Metric.ball z ρ))⁻¹ * ∫ w in Metric.ball z ρ, F w ∂ν) ν ∧
      ∫ z, (ν.real (Metric.ball z ρ))⁻¹ * ∫ w in Metric.ball z ρ, F w ∂ν ∂ν ≤
        D * ∫ w, F w ∂ν := by
  set v : X → ℝ := fun z ↦ ν.real (Metric.ball z ρ)
  have hv0 : ∀ z, 0 < v z := fun z ↦ hc.trans_le (hlow z)
  have hvm : Measurable v := measurable_measureReal_ball ρ
  set k : X → X → ℝ := fun z w ↦ (Metric.ball z ρ).indicator (fun w ↦ (v z)⁻¹ * F w) w with hk
  have hS : MeasurableSet {p : X × X | dist p.2 p.1 < ρ} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hkm : StronglyMeasurable (Function.uncurry k) := by
    have e : Function.uncurry k = {p : X × X | dist p.2 p.1 < ρ}.indicator
        fun p ↦ (v p.1)⁻¹ * F p.2 := by
      funext p
      rfl
    rw [e]
    exact (((hvm.comp measurable_fst).inv.stronglyMeasurable).mul
      (hF.comp_measurable measurable_snd)).indicator hS
  have hki : Integrable (Function.uncurry k) (ν.prod ν) := by
    refine Integrable.mono' ((integrable_const c⁻¹).mul_prod hFi) hkm.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have h1 : 0 ≤ (v p.1)⁻¹ * F p.2 := mul_nonneg (inv_nonneg.2 (hv0 _).le) (hF0 _)
    refine (norm_indicator_le_norm_self (fun w ↦ (v p.1)⁻¹ * F w) p.2).trans ?_
    rw [Real.norm_of_nonneg h1]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hlow _)) (hF0 _)
  have hleft : ∀ z, ∫ w, k z w ∂ν = (v z)⁻¹ * ∫ w in Metric.ball z ρ, F w ∂ν := fun z ↦ by
    rw [hk]
    dsimp only
    rw [integral_indicator measurableSet_ball, integral_const_mul]
  refine ⟨hki.integral_prod_left.congr (Eventually.of_forall hleft), ?_⟩
  have h2 : ∀ w, ∫ z, k z w ∂ν ≤ D * F w := by
    intro w
    have e : (fun z ↦ k z w) = fun z ↦ F w * (Metric.ball w ρ).indicator (fun z ↦ (v z)⁻¹) z := by
      funext z
      by_cases hz : dist w z < ρ
      · have hz' : z ∈ Metric.ball w ρ := by rwa [Metric.mem_ball, dist_comm]
        have hw : w ∈ Metric.ball z ρ := hz
        simp only [hk, Set.indicator_of_mem hw, Set.indicator_of_mem hz', mul_comm]
      · have hz' : z ∉ Metric.ball w ρ := by rwa [Metric.mem_ball, dist_comm]
        have hw : w ∉ Metric.ball z ρ := hz
        simp only [hk, Set.indicator_of_notMem hw, Set.indicator_of_notMem hz', mul_zero]
    rw [e, integral_const_mul, integral_indicator measurableSet_ball, mul_comm D]
    refine mul_le_mul_of_nonneg_left ?_ (hF0 w)
    have h3 : ∀ z ∈ Metric.ball w ρ, ‖(v z)⁻¹‖ ≤ D / v w := by
      intro z _
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hv0 z).le), inv_eq_one_div,
        div_le_div_iff₀ (hv0 z) (hv0 w), one_mul]
      exact hcomp z w
    have h4 := norm_setIntegral_le_of_norm_le_const (measure_lt_top ν (Metric.ball w ρ)) h3
    refine (le_abs_self _).trans (h4.trans_eq ?_)
    exact div_mul_cancel₀ _ (hv0 w).ne'
  calc ∫ z, (v z)⁻¹ * ∫ w in Metric.ball z ρ, F w ∂ν ∂ν = ∫ z, ∫ w, k z w ∂ν ∂ν := by
        simp only [hleft]
    _ = ∫ w, ∫ z, k z w ∂ν ∂ν := integral_integral_swap hki
    _ ≤ ∫ w, D * F w ∂ν := integral_mono hki.integral_prod_right (hFi.const_mul D) h2
    _ = D * ∫ w, F w ∂ν := integral_const_mul _ _

end Average

/-- A continuous function of `(s, w)` is integrable on the product of a bounded interval and a
compact space. -/
private theorem integrable_cylinder {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {g : ℝ × X → ℝ} (hg : Continuous g) (ρ : ℝ) :
    Integrable (fun p : ℝ × X ↦ g p ^ 2) ((volume.restrict (Set.Ioo (-ρ) ρ)).prod ν) := by
  have e : (volume.restrict (Set.Ioo (-ρ) ρ)).prod ν =
      (volume.prod ν).restrict (Set.Ioo (-ρ) ρ ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  exact ((hg.pow 2).continuousOn.integrableOn_compact
    ((isCompact_Icc (a := -ρ) (b := ρ)).prod isCompact_univ)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self le_rfl)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The set `D` is measurable. -/
private theorem measurableSet_goodSet {Λ ε ρ : ℝ} {f : M → ℝ} (hf : Continuous f) :
    MeasurableSet (goodSet S Λ ε ρ f) := by
  have hc : Continuous fun p : ℝ × M ↦ harmonicExt S Λ f p.1 p.2 := continuous_ext S _ _
  set F : M → ℝ := fun w ↦ ∫ s in Set.Ioo (-ρ) ρ, harmonicExt S Λ f s w ^ 2
  have hFm : StronglyMeasurable F :=
    ((hc.pow 2).stronglyMeasurable).integral_prod_left'
      (μ := volume.restrict (Set.Ioo (-ρ) ρ))
  have hswap : ∀ z : M, ∫ s in Set.Ioo (-ρ) ρ, ∫ w in Metric.ball z ρ,
      harmonicExt S Λ f s w ^ 2 ∂riemannianVolume I M =
      ∫ w in Metric.ball z ρ, F w ∂riemannianVolume I M := fun z ↦
    integral_integral_swap (integrable_cylinder (ν := (vol).restrict (Metric.ball z ρ)) hc ρ)
  unfold goodSet
  simp only [hswap]
  refine measurableSet_le (measurable_const.mul (Measurable.mul ?_ ?_))
    (hf.measurable.pow_const 2)
  · exact (measurable_const.mul (measurable_measureReal_ball ρ)).inv
  · exact (stronglyMeasurable_setIntegral_ball hFm ρ).measurable

/-- The norm of `f` is almost concentrated on `D`. -/
theorem exists_setIntegral_compl_goodSet_le (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ,
      ∫ x in (goodSet S Λ ε (r / Λ) f)ᶜ, f x ^ 2 ∂riemannianVolume I M ≤
        C * ε * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  have hS := h.isLocalized hm
  obtain ⟨D, hD, hcomp⟩ := exists_volume_ball_le_mul hS r
  obtain ⟨c, hc, hlow⟩ := hS.exists_le_volume
  refine ⟨D * Real.exp (2 * r), by positivity, fun ε hε Λ hΛ f hf ↦ ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set ρ := r / Λ with hρdef
  have hρ : 0 < ρ := div_pos hr hΛ0
  have hρr : ρ ≤ r := div_le_self hr.le hΛ
  have hfc : Continuous f := S.continuous_of_mem_E hf
  have hcont : Continuous fun p : ℝ × M ↦ harmonicExt S Λ f p.1 p.2 := continuous_ext S _ _
  set F : M → ℝ := fun w ↦ ∫ s in Set.Ioo (-ρ) ρ, harmonicExt S Λ f s w ^ 2
  have hFm : StronglyMeasurable F :=
    ((hcont.pow 2).stronglyMeasurable).integral_prod_left'
      (μ := volume.restrict (Set.Ioo (-ρ) ρ))
  have hF0 : ∀ w, 0 ≤ F w := fun w ↦ integral_nonneg fun s ↦ sq_nonneg _
  have hprod : Integrable (Function.uncurry fun s w ↦ harmonicExt S Λ f s w ^ 2)
      ((volume.restrict (Set.Ioo (-ρ) ρ)).prod (riemannianVolume I M)) :=
    integrable_cylinder (ν := riemannianVolume I M) hcont ρ
  have hFi : Integrable F (riemannianVolume I M) := hprod.integral_prod_right
  have hswap : ∀ z : M, ∫ s in Set.Ioo (-ρ) ρ, ∫ w in Metric.ball z ρ,
      harmonicExt S Λ f s w ^ 2 ∂riemannianVolume I M =
      ∫ w in Metric.ball z ρ, F w ∂riemannianVolume I M := fun z ↦
    integral_integral_swap (integrable_cylinder (ν := (vol).restrict (Metric.ball z ρ)) hcont ρ)
  have hmin : 0 < min ρ 1 := lt_min hρ one_pos
  have havg := integral_average_ball_le (ν := riemannianVolume I M) hFm hFi hF0
    (ρ := ρ) (D := D) (c := c * min ρ 1 ^ finrank ℝ E) (mul_pos hc (pow_pos hmin _))
    (fun z ↦ (hlow _ hmin (min_le_right _ _) z).trans
      (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))
    (fun z w ↦ hcomp ρ hρ hρr z w)
  set Φ : M → ℝ := fun z ↦ ε / (2 * ρ) * (((riemannianVolume I M).real (Metric.ball z ρ))⁻¹ *
    ∫ w in Metric.ball z ρ, F w ∂riemannianVolume I M) with hΦ
  have hΦi : Integrable Φ (riemannianVolume I M) := havg.1.const_mul _
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z ↦ mul_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun w ↦ hF0 w))
  have hle : ∀ z ∈ (goodSet S Λ ε ρ f)ᶜ, f z ^ 2 ≤ Φ z := by
    intro z hz
    have hz' := not_le.1 (show ¬ _ ≤ f z ^ 2 from hz)
    rw [hswap] at hz'
    refine hz'.le.trans_eq ?_
    rw [hΦ]
    dsimp only
    rw [mul_inv]
    ring
  have hfi : Integrable (fun x ↦ f x ^ 2) (riemannianVolume I M) :=
    BL.integrable_of_continuous_compact (hfc.pow 2)
  have h31 := (proposition31 S hΛ0 hr hf).2
  rw [← hρdef] at h31
  have hFint : ∫ w, F w ∂riemannianVolume I M =
      ∫ s in Set.Ioo (-ρ) ρ, ∫ w, harmonicExt S Λ f s w ^ 2 ∂riemannianVolume I M :=
    (integral_integral_swap hprod).symm
  rw [← hFint] at h31
  have hFle : ∫ w, F w ∂riemannianVolume I M ≤
      2 * ρ * Real.exp (2 * r) * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
    refine le_of_mul_le_mul_left (h31.trans_eq ?_) hΛ0
    rw [hρdef]
    field_simp
  calc ∫ x in (goodSet S Λ ε ρ f)ᶜ, f x ^ 2 ∂riemannianVolume I M
      ≤ ∫ x in (goodSet S Λ ε ρ f)ᶜ, Φ x ∂riemannianVolume I M :=
        setIntegral_mono_on hfi.integrableOn hΦi.integrableOn
          (measurableSet_goodSet hfc).compl hle
    _ ≤ ∫ x, Φ x ∂riemannianVolume I M := setIntegral_le_integral hΦi (Eventually.of_forall hΦ0)
    _ = ε / (2 * ρ) * ∫ z, ((riemannianVolume I M).real (Metric.ball z ρ))⁻¹ *
          ∫ w in Metric.ball z ρ, F w ∂riemannianVolume I M ∂riemannianVolume I M :=
        integral_const_mul _ _
    _ ≤ ε / (2 * ρ) * (D * (2 * ρ * Real.exp (2 * r) *
          ∫ x, f x ^ 2 ∂riemannianVolume I M)) :=
        mul_le_mul_of_nonneg_left (havg.2.trans (mul_le_mul_of_nonneg_left hFle hD.le))
          (by positivity)
    _ = D * Real.exp (2 * r) * ε * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
        field_simp

omit [Nonempty M] in
/-- The inequality of Proposition 5.11 for bounded `L`: sets of measure at least `δ` control the
norm in the finite dimensional space `E_{L₀}`. -/
theorem exists_integral_le_of_measure_ge (h : S.IsLaplace I) (Λ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ S.E Λ₀, ∀ A : Set M,
      δ ≤ (riemannianVolume I M).real A →
        ∫ x, f x ^ 2 ∂riemannianVolume I M ≤ C * ∫ x in A, f x ^ 2 ∂riemannianVolume I M := by
  set B : (S.idx Λ₀ → ℝ) → M → ℝ := fun c x ↦ ∑ i, c i * S.φ i x with hB
  have hBc : ∀ c, Continuous (B c) := fun c ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (S.continuous_φ _)
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ x, ∑ i : S.idx Λ₀, |S.φ i x| ≤ K := by
    have hc : Continuous fun x ↦ ∑ i : S.idx Λ₀, |S.φ i x| :=
      continuous_finsetSum _ fun i _ ↦ (S.continuous_φ _).abs
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max K 1, lt_max_of_lt_right one_pos, fun x ↦ ?_⟩
    exact (le_abs_self _).trans ((hK x (Set.mem_univ x)).trans (le_max_left _ _))
  have hdiff : ∀ c c' x, |B c x - B c' x| ≤ K * dist c c' := by
    intro c c' x
    simp only [hB, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(c i - c' i) * S.φ i x| ≤ ∑ i : S.idx Λ₀, dist c c' * |S.φ i x| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_right (dist_le_pi_dist c c' i) (abs_nonneg _)
      _ ≤ K * dist c c' := by
          rw [← Finset.mul_sum, mul_comm K]
          exact mul_le_mul_of_nonneg_left (hK x) dist_nonneg
  -- the coefficients and the norm of the combinations
  have hsum : ∀ c : S.idx Λ₀ → ℝ, ∃ a : S.ι → ℝ, (∀ i : S.idx Λ₀, a i = c i) ∧
      B c = fun x ↦ ∑ i ∈ S.idx Λ₀, a i * S.φ i x := by
    intro c
    refine ⟨fun i ↦ if hi : i ∈ S.idx Λ₀ then c ⟨i, hi⟩ else 0, fun i ↦ ?_, ?_⟩
    · simp [i.property]
    · funext x
      rw [← Finset.sum_coe_sort (S.idx Λ₀)]
      simp [hB]
  have hmem : ∀ c, B c ∈ S.E Λ₀ := by
    intro c
    obtain ⟨a, -, e⟩ := hsum c
    rw [e]
    exact S.sum_mem_E a
  have hnorm : ∀ c, ∫ x, B c x ^ 2 ∂vol = ∑ i, c i ^ 2 := by
    intro c
    obtain ⟨a, ha, e⟩ := hsum c
    rw [S.integral_sq_eq_sum (hmem c), ← Finset.sum_coe_sort (S.idx Λ₀)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e, S.coef_sum, ite_eq_left (S.mem_idx.1 i.property), ha]
  -- uniform smallness of the sublevel sets on the unit sphere
  have hunif : ∃ η : ℝ, 0 < η ∧ ∀ c ∈ Metric.sphere (0 : S.idx Λ₀ → ℝ) 1,
      (riemannianVolume I M).real {x | |B c x| ≤ η} ≤ δ / 2 := by
    refine (isCompact_sphere (0 : S.idx Λ₀ → ℝ) 1).induction_on
      (p := fun s ↦ ∃ η : ℝ, 0 < η ∧ ∀ c ∈ s, (riemannianVolume I M).real {x | |B c x| ≤ η} ≤ δ / 2)
      ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨η, hη, ht⟩
      exact ⟨η, hη, fun c hc ↦ ht c (hst hc)⟩
    · rintro s t ⟨η, hη, hs⟩ ⟨η', hη', ht⟩
      refine ⟨min η η', lt_min hη hη', fun c hc ↦ ?_⟩
      rcases hc with hc | hc
      · exact (measureReal_mono (Set.ofPred_subset_ofPred.2
          fun x hx ↦ le_trans hx (min_le_left _ _))).trans (hs c hc)
      · exact (measureReal_mono (Set.ofPred_subset_ofPred.2
          fun x hx ↦ le_trans hx (min_le_right _ _))).trans (ht c hc)
    · intro c hc
      have hc0 : B c ≠ 0 := by
        intro h0
        have h1 := hnorm c
        simp only [h0, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          integral_zero] at h1
        have h2 : c = 0 := by
          funext i
          have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).1 h1.symm i
            (Finset.mem_univ _)
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        rw [h2, mem_sphere_zero_iff_norm, norm_zero] at hc
        exact zero_ne_one hc
      have hnull := volume_zeros_of_mem h (hmem c) hc0
      set T : ℕ → Set M := fun n ↦ {x | |B c x| ≤ 1 / ((n : ℝ) + 1)} with hT
      have hTm : ∀ n, MeasurableSet (T n) := fun n ↦
        (isClosed_le (hBc c).abs continuous_const).measurableSet
      have hTa : Antitone T := fun n n' hnn x hx ↦
        le_trans (show |B c x| ≤ 1 / ((n' : ℝ) + 1) from hx)
          (one_div_le_one_div_of_le (by positivity) (by simpa using hnn))
      have hinter : ⋂ n, T n = {x | B c x = 0} := by
        ext x
        simp only [Set.mem_iInter, hT, Set.mem_ofPred_eq]
        constructor
        · intro hx
          have h0 : |B c x| ≤ 0 :=
            ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hx
          exact abs_nonpos_iff.1 h0
        · intro hx n
          rw [hx, abs_zero]
          positivity
      have hlim := tendsto_measure_iInter_atTop (μ := vol) (fun n ↦ (hTm n).nullMeasurableSet) hTa
        ⟨0, measure_ne_top _ _⟩
      rw [hinter, hnull] at hlim
      obtain ⟨n, hn⟩ := (hlim.eventually_lt_const
        (ENNReal.ofReal_pos.2 (half_pos hδ))).exists
      set η : ℝ := 1 / ((n : ℝ) + 1)
      have hη0 : 0 < η := by positivity
      refine ⟨Metric.ball c (η / 2 / K), mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds _ (by positivity)), η / 2, half_pos hη0, fun c' hc' ↦ ?_⟩
      have hsub : {x | |B c' x| ≤ η / 2} ⊆ T n := by
        intro x hx
        have hd : K * dist c c' ≤ η / 2 := by
          rw [mul_comm, ← le_div_iff₀ hK0, dist_comm]
          exact (Metric.mem_ball.1 hc').le
        have h1 := (hdiff c c' x).trans hd
        have h2 := abs_sub_abs_le_abs_sub (B c x) (B c' x)
        have h3 : |B c' x| ≤ η / 2 := hx
        change |B c x| ≤ η
        linarith
      refine (measureReal_mono hsub).trans ?_
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le hn.le
  obtain ⟨η, hη, hunif⟩ := hunif
  set N : ℝ := (S.idx Λ₀).card + 1 with hN
  refine ⟨2 * N / (η ^ 2 * δ), by positivity, fun f hf A hA ↦ ?_⟩
  set c : S.idx Λ₀ → ℝ := fun i ↦ S.coef f i
  have hfc : f = B c := by
    funext x
    rw [S.eq_sum_coef hf x, ← Finset.sum_coe_sort (S.idx Λ₀)]
  rcases eq_or_ne c 0 with h0 | h0
  · have : f = 0 := by
      rw [hfc, h0]
      funext x
      simp [hB]
    simp [this]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 h0
  set u : S.idx Λ₀ → ℝ := ‖c‖⁻¹ • c with hu
  have hus : u ∈ Metric.sphere (0 : S.idx Λ₀ → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hfu : f = fun x ↦ ‖c‖ * B u x := by
    rw [hfc]
    funext x
    simp only [hB, hu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hmeas : MeasurableSet {x | η < |B u x|} :=
    (isOpen_lt continuous_const (hBc u).abs).measurableSet
  have h1 : δ / 2 ≤ ((vol).restrict A).real {x | η < |B u x|} := by
    rw [measureReal_restrict_apply hmeas]
    have h2 : (vol).real A ≤ (vol).real ({x | η < |B u x|} ∩ A) + (vol).real {x | |B u x| ≤ η} := by
      refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_union_le _ _)
      rcases lt_or_ge η |B u x| with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    have h3 := hunif u hus
    linarith
  have hu2 : Integrable (fun x ↦ B u x ^ 2) ((vol).restrict A) :=
    BL.integrable_of_continuous_compact ((hBc u).pow 2)
  have h4 : η ^ 2 * (δ / 2) ≤ ∫ x in A, B u x ^ 2 ∂vol := by
    refine le_trans (mul_le_mul_of_nonneg_left (h1.trans (measureReal_mono fun x hx ↦ ?_))
      (sq_nonneg η)) (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x ↦ sq_nonneg (B u x)) hu2 (η ^ 2))
    change η ^ 2 ≤ B u x ^ 2
    rw [← sq_abs (B u x)]
    exact pow_le_pow_left₀ hη.le (le_of_lt hx) 2
  have h5 : ∫ x, f x ^ 2 ∂vol ≤ ‖c‖ ^ 2 * N := by
    have h6 : ∫ x, B u x ^ 2 ∂vol ≤ N := by
      rw [hnorm u]
      have h8 : ∀ i, u i ^ 2 ≤ 1 := by
        intro i
        have h9 := norm_le_pi_norm u i
        rw [mem_sphere_zero_iff_norm.1 hus, Real.norm_eq_abs] at h9
        rwa [sq_le_one_iff_abs_le_one]
      refine (Finset.sum_le_sum fun i _ ↦ h8 i).trans ?_
      simp [hN]
    simp only [hfu, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  have h7 : ∫ x in A, f x ^ 2 ∂vol = ‖c‖ ^ 2 * ∫ x in A, B u x ^ 2 ∂vol := by
    simp only [hfu, mul_pow, integral_const_mul]
  refine h5.trans ?_
  rw [h7, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * ‖c‖ ^ 2 * N by positivity)
  linarith

/-- **Proposition 5.11.** A relatively dense sequence is Logvinenko–Sereda. -/
theorem proposition511 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L)) (hd : IsRelativelyDense (riemannianVolume I M) A) :
    IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A := by
  obtain ⟨r, hr, ρ₀, hρ₀, hdens⟩ := hd
  have hS := h.isLocalized hm
  obtain ⟨C₁, hC₁, hcompl⟩ := exists_setIntegral_compl_goodSet_le h hm
    (show 0 < 64 * r by positivity)
  set ε := 1 / (2 * C₁) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Λ₀, C₂, hΛ₀, hC₂, hloc⟩ := exists_local_estimate h hm hr hε0 hρ₀
  obtain ⟨D, _, hcomp⟩ := exists_volume_ball_le_mul hS r
  obtain ⟨c, hc, hlow⟩ := hS.exists_le_volume
  have hΛ₀0 : 0 < Λ₀ := one_pos.trans_le hΛ₀
  set δ' := ρ₀ * (c * min (r / Λ₀) 1 ^ finrank ℝ E)
  have hmin₀ : 0 < min (r / Λ₀) 1 := lt_min (div_pos hr hΛ₀0) one_pos
  have hδ'0 : 0 < δ' := mul_pos hρ₀ (mul_pos hc (pow_pos hmin₀ _))
  obtain ⟨C₃, hC₃, hbdd⟩ := exists_integral_le_of_measure_ge h Λ₀ hδ'0
  refine ⟨max (2 * (C₂ * D)) C₃, lt_max_of_lt_right hC₃, fun L hL f hf ↦ ?_⟩
  set Λ := √L
  have hΛ : 1 ≤ Λ := Real.one_le_sqrt.2 hL
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hfc : Continuous f := S.continuous_of_mem_E hf
  have hfi : Integrable (fun x ↦ f x ^ 2) vol := BL.integrable_of_continuous_compact (hfc.pow 2)
  have hA0 : 0 ≤ ∫ x in A L, f x ^ 2 ∂vol := integral_nonneg fun x ↦ sq_nonneg _
  set ρ := r / Λ
  have hρ0 : 0 < ρ := div_pos hr hΛ0
  have hVpos : ∀ z : M, 0 < (vol).real (Metric.ball z ρ) := fun z ↦ volume_ball_pos hS z hρ0
  have hdensV : ∀ z : M, ρ₀ * (vol).real (Metric.ball z ρ) ≤ (vol).real (A L ∩ Metric.ball z ρ) :=
    fun z ↦ (le_div_iff₀ (hVpos z)).1 (hdens L hL z)
  rcases lt_or_ge Λ Λ₀ with hlt | hge
  · have hmeas : δ' ≤ (riemannianVolume I M).real (A L) := by
      obtain ⟨z⟩ := ‹Nonempty M›
      have hmin : min (r / Λ₀) 1 ≤ min ρ 1 :=
        min_le_min (div_le_div_of_nonneg_left hr.le hΛ0 hlt.le) le_rfl
      have h1 : c * min (r / Λ₀) 1 ^ finrank ℝ E ≤ (riemannianVolume I M).real (Metric.ball z ρ) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin₀.le hmin _) hc.le).trans
          ((hlow _ (lt_min hρ0 one_pos) (min_le_right _ _) z).trans
            (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))
      exact (mul_le_mul_of_nonneg_left h1 hρ₀.le).trans
        ((hdensV z).trans (measureReal_mono Set.inter_subset_left))
    exact (hbdd f (S.E_mono hlt.le hf) (A L) hmeas).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA0)
  · set G := goodSet S Λ ε (64 * r / Λ) f with hG
    have hGm : MeasurableSet G := measurableSet_goodSet hfc
    have hhalf : ∫ x, f x ^ 2 ∂vol ≤ 2 * ∫ x in G, f x ^ 2 ∂vol := by
      have h1 := hcompl ε hε0 Λ hΛ f hf
      rw [← hG, show C₁ * ε = 1 / 2 by rw [hε]; field_simp] at h1
      have h2 := integral_add_compl hGm hfi
      linarith
    set F : M → ℝ := (A L).indicator fun x ↦ f x ^ 2 with hF
    have hFm : StronglyMeasurable F := (hfc.pow 2).stronglyMeasurable.indicator (hA L)
    have hFi : Integrable F vol := hfi.indicator (hA L)
    have hF0 : ∀ x, 0 ≤ F x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
    have hmin : 0 < min ρ 1 := lt_min hρ0 one_pos
    have havg := integral_average_ball_le (ν := vol) hFm hFi hF0
      (ρ := ρ) (D := D) (c := c * min ρ 1 ^ finrank ℝ E) (mul_pos hc (pow_pos hmin _))
      (fun z ↦ (hlow _ hmin (min_le_right _ _) z).trans
        (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _))))
      (fun z w ↦ hcomp ρ hρ0 (div_le_self hr.le hΛ) z w)
    have hpt : ∀ w ∈ G, f w ^ 2 ≤ C₂ * (((riemannianVolume I M).real (Metric.ball w ρ))⁻¹ *
        ∫ x in Metric.ball w ρ, F x ∂vol) := by
      intro w hw
      refine (hloc Λ hge f hf (A L) (hA L) w hw (hdensV w)).trans_eq ?_
      rw [hF, setIntegral_indicator (hA L), Set.inter_comm, div_eq_mul_inv, mul_assoc]
    have h3 : ∫ x in G, f x ^ 2 ∂vol ≤ C₂ * (D * ∫ x in A L, f x ^ 2 ∂vol) := by
      have hΦi := havg.1.const_mul C₂
      calc ∫ x in G, f x ^ 2 ∂vol
          ≤ ∫ w in G, C₂ * (((vol).real (Metric.ball w ρ))⁻¹ *
              ∫ x in Metric.ball w ρ, F x ∂vol) ∂vol :=
            setIntegral_mono_on hfi.integrableOn hΦi.integrableOn hGm hpt
        _ ≤ ∫ w, C₂ * (((vol).real (Metric.ball w ρ))⁻¹ *
              ∫ x in Metric.ball w ρ, F x ∂vol) ∂vol :=
            setIntegral_le_integral hΦi (Eventually.of_forall fun w ↦ mul_nonneg hC₂.le
              (mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun x ↦ hF0 x)))
        _ ≤ C₂ * (D * ∫ x in A L, f x ^ 2 ∂vol) := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left (havg.2.trans_eq ?_) hC₂.le
            rw [hF, integral_indicator (hA L)]
    calc ∫ x, f x ^ 2 ∂vol ≤ 2 * ∫ x in G, f x ^ 2 ∂vol := hhalf
      _ ≤ 2 * (C₂ * D) * ∫ x in A L, f x ^ 2 ∂vol := by linarith
      _ ≤ max (2 * (C₂ * D)) C₃ * ∫ x in A L, f x ^ 2 ∂vol :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hA0

/-- **Theorem 5.6 (= Theorem 1.1).** -/
theorem theorem56 (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {A : ℝ → Set M}
    (hA : ∀ L, MeasurableSet (A L)) :
    IsLogvinenkoSereda (riemannianVolume I M) (fun L ↦ S.E (√L)) A ↔
      IsRelativelyDense (riemannianVolume I M) A :=
  ⟨proposition58 h hm hA, proposition511 h hm hA⟩

end CLS
