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
/-- `c min(ρ, 1)^m ≤ vol(B(z, ρ))` for every radius `ρ > 0`. -/
theorem exists_mul_min_pow_le_volume_ball (h : S.IsLocalized (finrank ℝ E)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ∀ z : M,
      c * min ρ 1 ^ finrank ℝ E ≤ (riemannianVolume I M).real (Metric.ball z ρ) := by
  obtain ⟨c, hc, hlow⟩ := h.exists_le_volume
  exact ⟨c, hc, fun ρ hρ z ↦ (hlow _ (lt_min hρ one_pos) (min_le_right _ _) z).trans
    (measureReal_mono (Metric.ball_subset_ball (min_le_left _ _)))⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- Two balls of the same radius `ρ ≤ r` have comparable volumes. -/
theorem exists_volume_ball_le_mul (h : S.IsLocalized (finrank ℝ E)) (r : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ z w : M,
      (riemannianVolume I M).real (Metric.ball w ρ) ≤
        D * (riemannianVolume I M).real (Metric.ball z ρ) := by
  obtain ⟨C, hC, hup⟩ := h.exists_volume_le
  obtain ⟨c, hc, hlow⟩ := exists_mul_min_pow_le_volume_ball h
  set R := max r 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := one_pos.trans_le hR1
  refine ⟨C * R ^ finrank ℝ E / c, by positivity, fun ρ hρ hρr z w ↦ ?_⟩
  have hmin : ρ / R ≤ min ρ 1 := le_min (div_le_self hρ.le hR1)
    ((div_le_one hR0).2 (hρr.trans (le_max_left _ _)))
  have h1 : c * (ρ / R) ^ finrank ℝ E ≤ (riemannianVolume I M).real (Metric.ball z ρ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmin _) hc.le).trans
      (hlow ρ hρ z)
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
  obtain ⟨c, hc, hlow⟩ := exists_mul_min_pow_le_volume_ball h
  exact (mul_pos hc (pow_pos (lt_min hρ one_pos) _)).trans_le (hlow ρ hρ z)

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
/-- The square of the extension, integrated in `s` over `(-ρ, ρ)`, is measurable. -/
private theorem stronglyMeasurable_timeIntegral {Λ ρ : ℝ} {f : M → ℝ} :
    StronglyMeasurable fun w ↦ ∫ s in Set.Ioo (-ρ) ρ, harmonicExt S Λ f s w ^ 2 := by
  have hc : Continuous fun p : ℝ × M ↦ harmonicExt S Λ f p.1 p.2 := continuous_ext S _ _
  exact (hc.pow 2).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Ioo (-ρ) ρ))

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The integral of `|h|²` over a cylinder, with the time integration inside. -/
private theorem setIntegral_cylinder_swap {Λ ρ : ℝ} {f : M → ℝ} (U : Set M) :
    ∫ s in Set.Ioo (-ρ) ρ, ∫ w in U, harmonicExt S Λ f s w ^ 2 ∂riemannianVolume I M =
      ∫ w in U, (∫ s in Set.Ioo (-ρ) ρ, harmonicExt S Λ f s w ^ 2) ∂riemannianVolume I M :=
  integral_integral_swap (integrable_cylinder (ν := (vol).restrict U)
    (g := fun p : ℝ × M ↦ harmonicExt S Λ f p.1 p.2) (continuous_ext S _ _) ρ)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The set `D` is measurable. -/
private theorem measurableSet_goodSet {Λ ε ρ : ℝ} {f : M → ℝ} (hf : Continuous f) :
    MeasurableSet (goodSet S Λ ε ρ f) := by
  unfold goodSet
  simp only [setIntegral_cylinder_swap]
  refine measurableSet_le (measurable_const.mul (Measurable.mul ?_ ?_))
    (hf.measurable.pow_const 2)
  · exact (measurable_const.mul (measurable_measureReal_ball ρ)).inv
  · exact (stronglyMeasurable_setIntegral_ball stronglyMeasurable_timeIntegral ρ).measurable

/-- The norm of `f` is almost concentrated on `D`. -/
theorem exists_setIntegral_compl_goodSet_le (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ Λ : ℝ, 1 ≤ Λ → ∀ f ∈ S.E Λ,
      ∫ x in (goodSet S Λ ε (r / Λ) f)ᶜ, f x ^ 2 ∂riemannianVolume I M ≤
        C * ε * ∫ x, f x ^ 2 ∂riemannianVolume I M := by
  have hS := h.isLocalized hm
  obtain ⟨D, hD, hcomp⟩ := exists_volume_ball_le_mul hS r
  obtain ⟨c, hc, hlow⟩ := exists_mul_min_pow_le_volume_ball hS
  refine ⟨D * Real.exp (2 * r), by positivity, fun ε hε Λ hΛ f hf ↦ ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set ρ := r / Λ with hρdef
  have hρ : 0 < ρ := div_pos hr hΛ0
  have hρr : ρ ≤ r := div_le_self hr.le hΛ
  have hfc : Continuous f := S.continuous_of_mem_E hf
  have hcont : Continuous fun p : ℝ × M ↦ harmonicExt S Λ f p.1 p.2 := continuous_ext S _ _
  set F : M → ℝ := fun w ↦ ∫ s in Set.Ioo (-ρ) ρ, harmonicExt S Λ f s w ^ 2
  have hFm : StronglyMeasurable F := stronglyMeasurable_timeIntegral
  have hF0 : ∀ w, 0 ≤ F w := fun w ↦ integral_nonneg fun s ↦ sq_nonneg _
  have hprod : Integrable (Function.uncurry fun s w ↦ harmonicExt S Λ f s w ^ 2)
      ((volume.restrict (Set.Ioo (-ρ) ρ)).prod (riemannianVolume I M)) :=
    integrable_cylinder (ν := riemannianVolume I M) hcont ρ
  have hFi : Integrable F (riemannianVolume I M) := hprod.integral_prod_right
  have hmin : 0 < min ρ 1 := lt_min hρ one_pos
  have havg := integral_average_ball_le (ν := riemannianVolume I M) hFm hFi hF0
    (ρ := ρ) (D := D) (c := c * min ρ 1 ^ finrank ℝ E) (mul_pos hc (pow_pos hmin _))
    (hlow ρ hρ) (fun z w ↦ hcomp ρ hρ hρr z w)
  set Φ : M → ℝ := fun z ↦ ε / (2 * ρ) * (((riemannianVolume I M).real (Metric.ball z ρ))⁻¹ *
    ∫ w in Metric.ball z ρ, F w ∂riemannianVolume I M) with hΦ
  have hΦi : Integrable Φ (riemannianVolume I M) := havg.1.const_mul _
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z ↦ mul_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun w ↦ hF0 w))
  have hle : ∀ z ∈ (goodSet S Λ ε ρ f)ᶜ, f z ^ 2 ≤ Φ z := by
    intro z hz
    have hz' := not_le.1 (show ¬ _ ≤ f z ^ 2 from hz)
    rw [setIntegral_cylinder_swap] at hz'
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

section Sublevel

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {g : X → ℝ}

/-- If the zeros of `g` are a null set, then the sublevel sets `{|g| ≤ η}` have small measure for
`η` small. -/
private theorem exists_measureReal_abs_le_le (hg : Measurable g) (h0 : ν {x | g x = 0} = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ν.real {x | |g x| ≤ η} ≤ δ := by
  set T : ℕ → Set X := fun n ↦ {x | |g x| ≤ 1 / ((n : ℝ) + 1)} with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n ↦
    measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
  have hTa : Antitone T := fun n n' hnn x hx ↦
    le_trans (show |g x| ≤ 1 / ((n' : ℝ) + 1) from hx)
      (one_div_le_one_div_of_le (by positivity) (by simpa using hnn))
  have hinter : ⋂ n, T n = {x | g x = 0} := by
    ext x
    simp only [Set.mem_iInter, hT, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hx)
    · intro hx n
      rw [hx, abs_zero]
      positivity
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun n ↦ (hTm n).nullMeasurableSet) hTa
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, ENNReal.toReal_le_of_le_ofReal hδ.le hn.le⟩

/-- If `{|g| ≤ η}` has measure at most `δ / 2`, then every set of measure at least `δ` carries at
least `η² δ / 2` of the integral of `g²`. -/
private theorem sq_mul_le_setIntegral_sq (hg : Measurable g) {η δ : ℝ} (hη : 0 < η)
    (hsmall : ν.real {x | |g x| ≤ η} ≤ δ / 2) {A : Set X} (hA : δ ≤ ν.real A)
    (hi : Integrable (fun x ↦ g x ^ 2) (ν.restrict A)) :
    η ^ 2 * (δ / 2) ≤ ∫ x in A, g x ^ 2 ∂ν := by
  have hmeas : MeasurableSet {x | η < |g x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have h1 : δ / 2 ≤ (ν.restrict A).real {x | η < |g x|} := by
    rw [measureReal_restrict_apply hmeas]
    have h2 : ν.real A ≤ ν.real ({x | η < |g x|} ∩ A) + ν.real {x | |g x| ≤ η} := by
      refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_union_le _ _)
      rcases lt_or_ge η |g x| with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left (h1.trans (measureReal_mono fun x hx ↦ ?_))
    (sq_nonneg η)) (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x ↦ sq_nonneg (g x)) hi (η ^ 2))
  change η ^ 2 ≤ g x ^ 2
  rw [← sq_abs (g x)]
  exact pow_le_pow_left₀ hη.le (le_of_lt hx) 2

end Sublevel

section Combination

/-- The combination `∑ c_i φ_i` of the eigenfunctions of `E_Λ`. -/
private noncomputable def combination (S : BL.SpectralSystem M (riemannianVolume I M)) (Λ : ℝ)
    (c : S.idx Λ → ℝ) (x : M) : ℝ :=
  ∑ i, c i * S.φ i x

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The combinations are continuous. -/
private theorem continuous_combination (Λ : ℝ) (c : S.idx Λ → ℝ) :
    Continuous (combination S Λ c) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (S.continuous_φ _)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- A combination belongs to `E_Λ`, and the square of its norm is `∑ c_i²`. -/
private theorem combination_mem_E_and_integral_sq (Λ : ℝ) (c : S.idx Λ → ℝ) :
    combination S Λ c ∈ S.E Λ ∧
      ∫ x, combination S Λ c x ^ 2 ∂riemannianVolume I M = ∑ i, c i ^ 2 := by
  obtain ⟨a, ha, e⟩ : ∃ a : S.ι → ℝ, (∀ i : S.idx Λ, a i = c i) ∧
      combination S Λ c = fun x ↦ ∑ i ∈ S.idx Λ, a i * S.φ i x := by
    refine ⟨fun i ↦ if hi : i ∈ S.idx Λ then c ⟨i, hi⟩ else 0, fun i ↦ ?_, ?_⟩
    · simp [i.property]
    · funext x
      rw [← Finset.sum_coe_sort (S.idx Λ)]
      simp [combination]
  have hmem : combination S Λ c ∈ S.E Λ := by
    rw [e]
    exact S.sum_mem_E a
  refine ⟨hmem, ?_⟩
  rw [S.integral_sq_eq_sum hmem, ← Finset.sum_coe_sort (S.idx Λ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e, S.coef_sum, ite_eq_left (S.mem_idx.1 i.property), ha]

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The combinations depend on the coefficients in a Lipschitz way, uniformly in the point. -/
private theorem exists_abs_combination_sub_le (Λ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ c c' x, |combination S Λ c x - combination S Λ c' x| ≤ K * dist c c' := by
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ x, ∑ i : S.idx Λ, |S.φ i x| ≤ K := by
    have hc : Continuous fun x ↦ ∑ i : S.idx Λ, |S.φ i x| :=
      continuous_finsetSum _ fun i _ ↦ (S.continuous_φ _).abs
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max K 1, lt_max_of_lt_right one_pos, fun x ↦ ?_⟩
    exact (le_abs_self _).trans ((hK x (Set.mem_univ x)).trans (le_max_left _ _))
  refine ⟨K, hK0, fun c c' x ↦ ?_⟩
  simp only [combination, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(c i - c' i) * S.φ i x| ≤ ∑ i : S.idx Λ, dist c c' * |S.φ i x| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_right (dist_le_pi_dist c c' i) (abs_nonneg _)
    _ ≤ K * dist c c' := by
        rw [← Finset.mul_sum, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK x) dist_nonneg

omit [Nonempty M] in
/-- The sublevel sets of the normalised functions of `E_Λ` are uniformly small. -/
private theorem exists_uniform_sublevel (h : S.IsLaplace I) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ c ∈ Metric.sphere (0 : S.idx Λ → ℝ) 1,
      (riemannianVolume I M).real {x | |combination S Λ c x| ≤ η} ≤ δ := by
  obtain ⟨K, hK0, hdiff⟩ := exists_abs_combination_sub_le (S := S) Λ
  refine (isCompact_sphere (0 : S.idx Λ → ℝ) 1).induction_on
    (p := fun s ↦ ∃ η : ℝ, 0 < η ∧ ∀ c ∈ s,
      (riemannianVolume I M).real {x | |combination S Λ c x| ≤ η} ≤ δ)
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
    have hc0 : combination S Λ c ≠ 0 := by
      intro h0
      have h1 := (combination_mem_E_and_integral_sq (S := S) Λ c).2
      simp only [h0, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero] at h1
      have h2 : c = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).1 h1.symm i
          (Finset.mem_univ _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [h2, mem_sphere_zero_iff_norm, norm_zero] at hc
      exact zero_ne_one hc
    have hnull := volume_zeros_of_mem h (combination_mem_E_and_integral_sq Λ c).1 hc0
    obtain ⟨η, hη0, hη⟩ := exists_measureReal_abs_le_le
      (continuous_combination Λ c).measurable hnull hδ
    refine ⟨Metric.ball c (η / 2 / K), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ (by positivity)), η / 2, half_pos hη0, fun c' hc' ↦ ?_⟩
    refine (measureReal_mono fun x hx ↦ ?_).trans hη
    have hd : K * dist c c' ≤ η / 2 := by
      rw [mul_comm, ← le_div_iff₀ hK0, dist_comm]
      exact (Metric.mem_ball.1 hc').le
    have h1 := (hdiff c c' x).trans hd
    have h2 := abs_sub_abs_le_abs_sub (combination S Λ c x) (combination S Λ c' x)
    have h3 : |combination S Λ c' x| ≤ η / 2 := hx
    change |combination S Λ c x| ≤ η
    linarith

end Combination

omit [Nonempty M] in
/-- The inequality of Proposition 5.11 for bounded `L`: sets of measure at least `δ` control the
norm in the finite dimensional space `E_{L₀}`. -/
theorem exists_integral_le_of_measure_ge (h : S.IsLaplace I) (Λ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ S.E Λ₀, ∀ A : Set M,
      δ ≤ (riemannianVolume I M).real A →
        ∫ x, f x ^ 2 ∂riemannianVolume I M ≤ C * ∫ x in A, f x ^ 2 ∂riemannianVolume I M := by
  obtain ⟨η, hη, hunif⟩ := exists_uniform_sublevel h Λ₀ (half_pos hδ)
  set N : ℝ := (S.idx Λ₀).card + 1 with hN
  refine ⟨2 * N / (η ^ 2 * δ), by positivity, fun f hf A hA ↦ ?_⟩
  set c : S.idx Λ₀ → ℝ := fun i ↦ S.coef f i
  set B := combination S Λ₀ with hB
  have hfc : f = B c := by
    funext x
    rw [S.eq_sum_coef hf x, ← Finset.sum_coe_sort (S.idx Λ₀)]
    rfl
  rcases eq_or_ne c 0 with h0 | h0
  · have : f = 0 := by
      rw [hfc, h0]
      funext x
      simp [hB, combination]
    simp [this]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 h0
  set u : S.idx Λ₀ → ℝ := ‖c‖⁻¹ • c with hu
  have hus : u ∈ Metric.sphere (0 : S.idx Λ₀ → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hfu : f = fun x ↦ ‖c‖ * B u x := by
    rw [hfc]
    funext x
    simp only [hB, combination, hu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have h4 : η ^ 2 * (δ / 2) ≤ ∫ x in A, B u x ^ 2 ∂vol :=
    sq_mul_le_setIntegral_sq (continuous_combination Λ₀ u).measurable hη (hunif u hus) hA
      (BL.integrable_of_continuous_compact ((continuous_combination Λ₀ u).pow 2))
  have h5 : ∫ x, f x ^ 2 ∂vol ≤ ‖c‖ ^ 2 * N := by
    have h6 : ∫ x, B u x ^ 2 ∂vol ≤ N := by
      rw [hB, (combination_mem_E_and_integral_sq Λ₀ u).2]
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
  obtain ⟨c, hc, hlow⟩ := exists_mul_min_pow_le_volume_ball hS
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
          (hlow ρ hρ0 z)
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
      (hlow ρ hρ0) (fun z w ↦ hcomp ρ hρ0 (div_le_self hr.le hΛ) z w)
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
