/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.SubMean
public import CarlesonLS.ZeroSet
public import CarlesonLS.BlowUp.Tools

/-!
# The steps of the blow-up argument

The change of variables in an adapted chart, the bounds of the rescaled harmonic extensions, the
harmonicity of their limits and the contradiction with the concentration of the measures.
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

section Helpers

variable {m : ℕ}

/-- The change of variables `y = a + ρ x` in an integral over `ℝ^m`. -/
private lemma setIntegral_affine_image (a : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ)
    {s : Set (EuclideanSpace ℝ (Fin m))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ y in (fun x ↦ a + ρ • x) '' s, g y = ρ ^ m * ∫ x in s, g (a + ρ • x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (f := fun x ↦ a + ρ • x)
    (f' := fun _ ↦ ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) hs
    (fun x _ ↦ (((hasFDerivAt_id x).const_smul ρ).const_add a).hasFDerivWithinAt)
    (fun x _ y _ hxy ↦ smul_right_injective _ hρ.ne' (add_left_cancel hxy)) g
  have hdet : (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).det = ρ ^ m := by
    simp [ContinuousLinearMap.det]
  rw [h, ← integral_const_mul]
  simp only [hdet, abs_of_pos (pow_pos hρ m), smul_eq_mul]

/-- The integral over `s ⊆ (-T, T)` of a partial integral of a nonnegative continuous function is
well defined. -/
private lemma integrableOn_slice {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : ℝ × X → ℝ} (hg : Continuous g) (U : Set X) (a b : ℝ) :
    IntegrableOn (fun s ↦ ∫ w in U, g (s, w) ∂μ) (Set.Ioo a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc a b ×ˢ (Set.univ : Set X)) hg.continuousOn
  refine IntegrableOn.of_bound measure_Ioo_lt_top ?_ (C * μ.real U) ?_
  · exact (hg.stronglyMeasurable.integral_prod_right' (ν := μ.restrict U)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      fun w _ ↦ hC (s, w) ⟨Set.Ioo_subset_Icc_self hs, Set.mem_univ _⟩

/-- Monotonicity of the integrals of a nonnegative continuous function over cylinders. -/
private lemma integral_cylinder_mono {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : ℝ × X → ℝ} (hg : Continuous g) (hg0 : ∀ p, 0 ≤ g p)
    {U V : Set X} (hUV : U ⊆ V) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    ∫ s in Set.Ioo a b, ∫ w in U, g (s, w) ∂μ ≤ ∫ s in Set.Ioo a' b', ∫ w in V, g (s, w) ∂μ := by
  have hint (s : ℝ) : Integrable (fun w ↦ g (s, w)) μ :=
    (hg.comp (Continuous.prodMk_right s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_mono_on (integrableOn_slice hg U a b) (integrableOn_slice hg V a b)
    measurableSet_Ioo fun s _ ↦ ?_).trans (setIntegral_mono_set (integrableOn_slice hg V a' b')
      (ae_of_all _ fun s ↦ integral_nonneg fun w ↦ hg0 _)
      (ae_of_all _ (Set.Ioo_subset_Ioo ha hb)))
  exact setIntegral_mono_set (hint s).integrableOn (ae_of_all _ fun w ↦ hg0 _) (ae_of_all _ hUV)

end Helpers

namespace AdaptedChart

variable {p : M} (c : AdaptedChart I p)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The parametrization of an adapted chart agrees on the ball with a measurable map. -/
private lemma exists_measurable_eqOn_Θ :
    ∃ Θ' : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M,
      Measurable Θ' ∧ Set.EqOn Θ' c.Θ (Metric.ball 0 c.R) := by
  classical
  exact ⟨(Metric.ball 0 c.R).piecewise c.Θ (fun _ ↦ p),
    c.continuousOn_Θ.measurable_piecewise continuousOn_const measurableSet_ball,
    Set.piecewise_eqOn _ _ _⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The change of variables `y = Θ x`. -/
private lemma setIntegral_image {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : s ⊆ Metric.ball 0 c.R) (hsm : MeasurableSet s) {g : M → ℝ} (hg : Continuous g) :
    ∫ y in c.Θ '' s, g y ∂riemannianVolume I M = ∫ x in s, c.J x * g (c.Θ x) := by
  obtain ⟨Θ', hΘ', heq⟩ := c.exists_measurable_eqOn_Θ
  have hJ : AEMeasurable (fun x ↦ ENNReal.ofReal (c.J x)) (volume.restrict s) :=
    ((c.contDiffOn_J.continuousOn.mono hs).aemeasurable hsm).ennreal_ofReal
  have hmap : Measure.map Θ' ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (c.J x)) =
      (riemannianVolume I M).restrict (c.Θ '' s) := by
    ext T hT
    have h1 : T ∩ c.Θ '' s = c.Θ '' (Θ' ⁻¹' T ∩ s) := by
      rw [Set.inter_comm (Θ' ⁻¹' T), (heq.mono hs).inter_preimage_eq, Set.image_inter_preimage,
        Set.inter_comm]
    rw [Measure.map_apply hΘ' hT, Measure.restrict_apply hT,
      withDensity_apply _ (hΘ' hT), Measure.restrict_restrict (hΘ' hT), h1,
      c.measure_image _ (Set.inter_subset_right.trans hs) ((hΘ' hT).inter hsm)]
  rw [← hmap, integral_map hΘ'.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hJ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hsm fun x hx ↦ ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (c.J_pos x (hs hx)).le, heq (hs hx)]

/-! ### The traces of the sets `A ∩ B(w, ρ)` in the rescaled variables -/

/-- The set of the `y` in the closed ball of radius `2` with `Θ(x + ρ y) ∈ A ∩ B(Θ x, ρ)`. -/
private noncomputable def rescaledSet (x : EuclideanSpace ℝ (Fin (finrank ℝ E))) (ρ : ℝ)
    (A : Set M) :
    Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
  Metric.closedBall 0 2 ∩ (fun y ↦ x + ρ • y) ⁻¹' (c.Θ ⁻¹' (A ∩ Metric.ball (c.Θ x) ρ))

variable {x : EuclideanSpace ℝ (Fin (finrank ℝ E))} {ρ : ℝ} {A : Set M}

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The points `x + ρ y`, `|y| ≤ 2`, stay in the ball of radius `R / 2`. -/
private lemma norm_add_smul_lt (hρ : 0 < ρ) (hx : ‖x‖ + 16 * ρ < c.R / 2)
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hy : ‖y‖ ≤ 2) : ‖x + ρ • y‖ < c.R / 2 :=
  (BlowUp.norm_add_smul_le x hρ.le hy).trans_lt (by linarith)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The map `y ↦ x + ρ y` sends the closed ball of radius `2` into the ball of the chart. -/
private lemma mapsTo_add_smul (hρ : 0 < ρ) (hx : ‖x‖ + 16 * ρ < c.R / 2) :
    Set.MapsTo (fun y ↦ x + ρ • y)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 2) (Metric.ball 0 c.R) :=
  fun _ hy ↦ mem_ball_zero_iff.2 ((c.norm_add_smul_lt hρ hx (mem_closedBall_zero_iff.1 hy)).trans
    (by linarith [c.R_pos]))

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The rescaled set is measurable. -/
private lemma measurableSet_rescaledSet (hρ : 0 < ρ) (hx : ‖x‖ + 16 * ρ < c.R / 2)
    (hA : MeasurableSet A) : MeasurableSet (c.rescaledSet x ρ A) := by
  obtain ⟨Θ', hΘ', heq⟩ := c.exists_measurable_eqOn_Θ
  have h : c.rescaledSet x ρ A = Metric.closedBall 0 2 ∩
      (fun y ↦ Θ' (x + ρ • y)) ⁻¹' (A ∩ Metric.ball (c.Θ x) ρ) := by
    refine Set.ext fun y ↦ and_congr_right fun hy ↦ ?_
    have e : Θ' (x + ρ • y) = c.Θ (x + ρ • y) := heq (c.mapsTo_add_smul hρ hx hy)
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, e]
  rw [h]
  exact measurableSet_closedBall.inter
    ((hΘ'.comp ((measurable_const_smul ρ).const_add x)) (hA.inter measurableSet_ball))

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The image of the rescaled set is `A ∩ B(Θ x, ρ)`, if this ball is well inside the image of
the chart. -/
private lemma image_rescaledSet (hρ : 0 < ρ) (hx : ‖x‖ + 16 * ρ < c.R / 2)
    (hd : dist (c.Θ x) p + ρ ≤ c.R / 2) :
    c.Θ '' ((fun y ↦ x + ρ • y) '' c.rescaledSet x ρ A) = A ∩ Metric.ball (c.Θ x) ρ := by
  refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨_, ⟨y, ⟨-, hyA⟩, rfl⟩, rfl⟩
    exact hyA
  have hxR : x ∈ Metric.ball 0 c.R := mem_ball_zero_iff.2 (by linarith [c.R_pos])
  have hz0 : z ∈ Metric.ball p (c.R / 2) :=
    Metric.ball_subset_ball' (hd.trans_eq' (add_comm _ _)) hz.2
  obtain ⟨u, hu, rfl⟩ := c.ball_subset hz0
  have h1 : ‖u - x‖ < 2 * ρ := by
    refine (c.le_dist u hu _ hxR).trans_lt ?_
    exact mul_lt_mul_of_pos_left (Metric.mem_ball.1 hz.2) two_pos
  set y := ρ⁻¹ • (u - x) with hy
  have huy : x + ρ • y = u := by rw [hy, smul_inv_smul₀ hρ.ne', add_sub_cancel]
  have hy2 : ‖y‖ ≤ 2 := by
    rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_comm]
    exact h1.le
  refine ⟨u, ⟨y, ⟨mem_closedBall_zero_iff.2 hy2, ?_⟩, huy⟩, rfl⟩
  rw [Set.mem_preimage, Set.mem_preimage, huy]
  exact hz

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- **The change of variables** `z = Θ(x + ρ y)` in an integral over `A ∩ B(Θ x, ρ)`. -/
private lemma setIntegral_inter_ball_eq (hρ : 0 < ρ) (hx : ‖x‖ + 16 * ρ < c.R / 2)
    (hd : dist (c.Θ x) p + ρ ≤ c.R / 2) (hA : MeasurableSet A) {g : M → ℝ} (hg : Continuous g) :
    ∫ z in A ∩ Metric.ball (c.Θ x) ρ, g z ∂riemannianVolume I M =
      ρ ^ finrank ℝ E *
        ∫ y in c.rescaledSet x ρ A, c.J (x + ρ • y) * g (c.Θ (x + ρ • y)) := by
  have hsub : (fun y ↦ x + ρ • y) '' c.rescaledSet x ρ A ⊆ Metric.ball 0 c.R := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.mapsTo_add_smul hρ hx hy.1
  have hm : MeasurableSet ((fun y ↦ x + ρ • y) '' c.rescaledSet x ρ A) :=
    (c.measurableSet_rescaledSet hρ hx hA).image_of_continuousOn_injOn (by fun_prop)
      fun y _ z _ hyz ↦ smul_right_injective _ hρ.ne' (add_left_cancel hyz)
  rw [← c.image_rescaledSet hρ hx hd, c.setIntegral_image hsub hm hg,
    setIntegral_affine_image x hρ (c.measurableSet_rescaledSet hρ hx hA)]

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The negation of (5.4) in the rescaled variables: the normalised trace
`|f(w)|⁻¹ f(Θ(x + ρ y))`, `w = Θ x`, has a small norm on the rescaled set. -/
private lemma setIntegral_rescaledSet_sq_le (hρ : 0 < ρ) (hx : ‖x‖ + 16 * ρ < c.R / 2)
    (hd : dist (c.Θ x) p + ρ ≤ c.R / 2) (hA : MeasurableSet A) {f : M → ℝ} (hf : Continuous f)
    (hfw : f (c.Θ x) ≠ 0) {N C : ℝ} (hN : 0 < N)
    (hVpos : 0 < (riemannianVolume I M).real (Metric.ball (c.Θ x) ρ))
    (hVle : (riemannianVolume I M).real (Metric.ball (c.Θ x) ρ) ≤ C * ρ ^ finrank ℝ E)
    (hbad : N / (riemannianVolume I M).real (Metric.ball (c.Θ x) ρ) *
      ∫ z in A ∩ Metric.ball (c.Θ x) ρ, f z ^ 2 ∂riemannianVolume I M < f (c.Θ x) ^ 2) :
    ∫ y in c.rescaledSet x ρ A,
      (|f (c.Θ x)|⁻¹ * f (c.Θ (x + ρ • y))) ^ 2 * c.J (x + ρ • y) ≤ C / N := by
  have h1 : ∫ y in c.rescaledSet x ρ A,
        (|f (c.Θ x)|⁻¹ * f (c.Θ (x + ρ • y))) ^ 2 * c.J (x + ρ • y) =
      (f (c.Θ x) ^ 2)⁻¹ *
        ∫ y in c.rescaledSet x ρ A, c.J (x + ρ • y) * f (c.Θ (x + ρ • y)) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (c.measurableSet_rescaledSet hρ hx hA) fun y _ ↦ ?_
    simp only [mul_pow, inv_pow, sq_abs]
    ring
  have h2 := c.setIntegral_inter_ball_eq hρ hx hd hA (g := fun z ↦ f z ^ 2) (hf.pow 2)
  rw [h2] at hbad
  set J := ∫ y in c.rescaledSet x ρ A, c.J (x + ρ • y) * f (c.Θ (x + ρ • y)) ^ 2
  set V := (riemannianVolume I M).real (Metric.ball (c.Θ x) ρ)
  have h5 : 0 < f (c.Θ x) ^ 2 := pow_two_pos_of_ne_zero hfw
  rw [h1, inv_mul_le_iff₀ h5, mul_div_assoc', le_div_iff₀ hN]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hVpos] at hbad
  refine le_of_mul_le_mul_left ?_ (pow_pos hρ (finrank ℝ E))
  calc ρ ^ finrank ℝ E * (J * N) = N * (ρ ^ finrank ℝ E * J) := by ring
    _ ≤ f (c.Θ x) ^ 2 * V := hbad.le
    _ ≤ f (c.Θ x) ^ 2 * (C * ρ ^ finrank ℝ E) := mul_le_mul_of_nonneg_left hVle h5.le
    _ = ρ ^ finrank ℝ E * (f (c.Θ x) ^ 2 * C) := by ring

end AdaptedChart

namespace BlowUp

variable {S : BL.SpectralSystem M (riemannianVolume I M)}

/-- **The bound of the harmonic extension** near a point of the set `D`: on the cylinder of radius
`32 ρ` around it, `|h| ≤ B |f(w)|`, where `B` depends only on `M` and `ε`. -/
theorem exists_abs_ext_le_of_good (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Λ ρ : ℝ) (f : M → ℝ) (w : M), 0 < ρ → 64 * ρ ≤ 1 →
      ε * ((2 * (64 * ρ) * (riemannianVolume I M).real (Metric.ball w (64 * ρ)))⁻¹ *
        ∫ s in Set.Ioo (-(64 * ρ)) (64 * ρ), ∫ u in Metric.ball w (64 * ρ),
          harmonicExt S Λ f s u ^ 2 ∂riemannianVolume I M) ≤ f w ^ 2 →
      ∀ (z : M) (s : ℝ), dist z w ≤ 32 * ρ → |s| ≤ 32 * ρ →
        |ext S (S.idx Λ) (S.coef f) s z| ≤ B * |f w| := by
  have hloc := h.isLocalized hm
  obtain ⟨Cv, hCv, hvol⟩ := hloc.exists_volume_le
  obtain ⟨cv, hcv, hvol'⟩ := hloc.exists_le_volume
  obtain ⟨C₀, hC₀, hsub⟩ := exists_sq_ext_le h hm
  set B := √(C₀ * 128 * Cv * 64 ^ finrank ℝ E / (32 ^ (finrank ℝ E + 1) * ε)) with hBdef
  refine ⟨B, Real.sqrt_pos.2 (by positivity), fun Λ ρ f w hρ h64 hgood z s hz hs ↦ ?_⟩
  set F := S.idx Λ
  set a := S.coef f
  set g : ℝ × M → ℝ := fun q ↦ ext S F a q.1 q.2 ^ 2
  have hgc : Continuous g := (continuous_ext S F a).pow 2
  set I₆₄ := ∫ t in Set.Ioo (-(64 * ρ)) (64 * ρ),
    ∫ u in Metric.ball w (64 * ρ), g (t, u) ∂riemannianVolume I M
  have h1 := hsub F a z s (32 * ρ) (by positivity) (by linarith [h64])
  have h2 : ∫ t in Set.Ioo (s - 32 * ρ) (s + 32 * ρ),
      ∫ u in Metric.ball z (32 * ρ), g (t, u) ∂riemannianVolume I M ≤ I₆₄ := by
    have hs' := abs_le.1 hs
    refine integral_cylinder_mono hgc (fun _ ↦ sq_nonneg _) ?_ (by linarith) (by linarith)
    exact Metric.ball_subset_ball' (by linarith)
  set V := (riemannianVolume I M).real (Metric.ball w (64 * ρ))
  have hVpos : 0 < V :=
    lt_of_lt_of_le (by positivity) (hvol' _ (by positivity) (h64) w)
  have h3 : I₆₄ ≤ f w ^ 2 * (2 * (64 * ρ) * (Cv * (64 * ρ) ^ finrank ℝ E)) / ε := by
    have h4 : ε * ((2 * (64 * ρ) * V)⁻¹ * I₆₄) ≤ f w ^ 2 := hgood
    rw [← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
    rw [le_div_iff₀ hε, mul_comm]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (hvol _ (by positivity) _) (by positivity)
  have h5 : ext S F a s z ^ 2 ≤ (B * |f w|) ^ 2 := by
    refine (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))).trans_eq ?_
    rw [mul_pow B, sq_abs, hBdef, Real.sq_sqrt (by positivity), mul_pow 64, mul_pow 32,
      pow_succ ρ (finrank ℝ E)]
    field_simp
    ring
  exact abs_le_of_sq_le_sq h5 (by positivity)

omit [I.Boundaryless] [IsRiemannianManifold I M] [Nonempty M] in
/-- The bound and the Lipschitz estimate of the rescaled harmonic extension
`K⁻¹ h(Θ(x + ρ X'), ρ s)`, `X = (X', s)`, on the ball of radius `8` of `ℝ^{m+1}`. -/
theorem rescaled_bounds {C₁ κ : ℝ} (hC₁ : 0 < C₁) (hκ : 0 < κ)
    (hlip : ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ B : ℝ), 0 < ρ → ρ ≤ 1 →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      ∀ w s, dist z w ≤ κ * ρ → |s - t| ≤ κ * ρ →
        |ext S F a s w - ext S F a t z| ≤ C₁ / ρ * (dist z w + |s - t|) * B)
    {p : M} (c : AdaptedChart I p) (F : Finset S.ι) (a : S.ι → ℝ)
    {x : EuclideanSpace ℝ (Fin (finrank ℝ E))} {ρ B K : ℝ} (hρ : 0 < ρ) (h64 : 64 * ρ ≤ 1)
    (hx : ‖x‖ + 16 * ρ < c.R / 2) (hK : 0 < K)
    (hB : ∀ (z : M) (s : ℝ), dist z (c.Θ x) ≤ 32 * ρ → |s| ≤ 32 * ρ → |ext S F a s z| ≤ B * K)
    (G : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit) → ℝ)
    (hG : ∀ X, G X = K⁻¹ * ext S F a (ρ * BlowUp.time X) (c.Θ (x + ρ • BlowUp.spatial X))) :
    (∀ X ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8, |G X| ≤ B) ∧
      ∀ X ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8,
        ∀ Y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8,
          dist X Y ≤ 8 * κ → |G X - G Y| ≤ 3 * C₁ * B / 16 * dist X Y := by
  have hBK := hB (c.Θ x) 0 (by rw [dist_self]; positivity) (by rw [abs_zero]; positivity)
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hBK) hK
  have hsp (X : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) (hX : ‖X‖ ≤ 8) :
      ‖x + ρ • BlowUp.spatial X‖ < c.R / 2 := by
    exact (norm_add_smul_le x hρ.le (T := 16) (by linarith [norm_spatial_le X])).trans_lt
      (by linarith)
  have hspR (X : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) (hX : ‖X‖ ≤ 8) :
      x + ρ • BlowUp.spatial X ∈ Metric.ball 0 c.R :=
    mem_ball_zero_iff.2 ((hsp X hX).trans (by linarith [c.R_pos]))
  have hxR : x ∈ Metric.ball 0 c.R :=
    mem_ball_zero_iff.2 (by linarith [hx, hρ, c.R_pos])
  have hdist (X : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) (hX : ‖X‖ ≤ 8) :
      dist (c.Θ (x + ρ • BlowUp.spatial X)) (c.Θ x) ≤ 16 * ρ := by
    refine (c.dist_le _ (hspR X hX) _ (hxR)).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hρ).le]
    nlinarith [BlowUp.norm_spatial_le X, hρ]
  have htime (X : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) (hX : ‖X‖ ≤ 8) :
      |ρ * BlowUp.time X| ≤ 8 * ρ := by
    rw [abs_mul, abs_of_pos (hρ), mul_comm]
    exact mul_le_mul_of_nonneg_right ((BlowUp.abs_time_le X).trans hX) (hρ).le
  have hcpos : 0 < K⁻¹ := inv_pos.2 hK
  refine ⟨fun X hX ↦ ?_, fun X hX Y hY hXY ↦ ?_⟩
  · rw [hG]
    rw [mem_closedBall_zero_iff] at hX
    rw [abs_mul, abs_of_pos (hcpos), inv_mul_le_iff₀ (hK),
      mul_comm K]
    exact hB _ _ ((hdist X hX).trans (by linarith [hρ]))
      ((htime X hX).trans (by linarith [hρ]))
  · rw [hG, hG]
    rw [mem_closedBall_zero_iff] at hX hY
    rw [dist_comm, dist_eq_norm] at hXY ⊢
    have h1 : dist (c.Θ (x + ρ • BlowUp.spatial X)) (c.Θ (x + ρ • BlowUp.spatial Y)) ≤
        2 * ρ * ‖Y - X‖ := by
      rw [dist_comm]
      refine (c.dist_le _ (hspR Y hY) _ (hspR X hX)).trans ?_
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul,
        Real.norm_of_nonneg hρ.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (BlowUp.norm_spatial_le _) (by positivity)
    have h2 : |ρ * BlowUp.time Y - ρ * BlowUp.time X| ≤ ρ * ‖Y - X‖ := by
      rw [← mul_sub, ← map_sub, abs_mul, abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left (BlowUp.abs_time_le _) hρ.le
    have h3 := hlip F a (c.Θ (x + ρ • BlowUp.spatial X)) (ρ * BlowUp.time X)
      (16 * ρ) (B * K) (by positivity) (by linarith [h64]) (fun u s hu hs ↦ by
        refine hB u s ?_ ?_
        · have h4 := dist_triangle_left u (c.Θ x) (c.Θ (x + ρ • BlowUp.spatial X))
          linarith [hdist X hX]
        · have h4 := abs_sub_abs_le_abs_sub s (ρ * BlowUp.time X)
          linarith [htime X hX])
      (c.Θ (x + ρ • BlowUp.spatial Y)) (ρ * BlowUp.time Y)
      (by
        refine h1.trans ?_
        nlinarith)
      (by
        refine h2.trans ?_
        nlinarith [mul_pos hκ hρ])
    have h5 : |ext S F a (ρ * BlowUp.time Y) (c.Θ (x + ρ • BlowUp.spatial Y)) -
        ext S F a (ρ * BlowUp.time X) (c.Θ (x + ρ • BlowUp.spatial X))| ≤
        3 * C₁ * B / 16 * ‖Y - X‖ * K := by
      refine h3.trans ?_
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (show 0 ≤ C₁ / (16 * ρ) by positivity)
      refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
      field_simp
      ring
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (hcpos),
      inv_mul_le_iff₀ (hK), mul_comm K]
    exact h5

omit [IsRiemannianManifold I M] [Nonempty M] in
/-- A uniform limit of rescaled harmonic extensions is harmonic in the ball of radius `8` of
`ℝ^{m+1}`: the rescaled metrics converge to the Euclidean one. -/
theorem harmonicOnNhd_of_tendsto_rescaled (h : S.IsLaplace I) {p : M} (c : AdaptedChart I p)
    (F : ℕ → Finset S.ι) (a : ℕ → S.ι → ℝ) (k : ℕ → ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E))} {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) (hx0 : Tendsto x atTop (𝓝 0))
    (hmaps : ∀ n, Set.MapsTo (fun X ↦ x n + ρ n • BlowUp.spatial X)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit)) 8) (Metric.ball 0 c.R))
    {G : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit) → ℝ}
    (hG : ∀ n X, G n X = k n *
      ext S (F n) (a n) (ρ n * BlowUp.time X) (c.Θ (x n + ρ n • BlowUp.spatial X)))
    {G₀ : EuclideanSpace ℝ (Fin (finrank ℝ E) ⊕ Unit) → ℝ}
    (hlim : TendstoUniformlyOn G G₀ atTop (Metric.ball 0 8)) :
    InnerProductSpace.HarmonicOnNhd G₀ (Metric.ball 0 8) := by
  set ψ : S.ι → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun i ↦ S.φ i ∘ c.Θ with hψdef
  have hψ (i : S.ι) : ContDiffOn ℝ ∞ (ψ i) (Metric.ball 0 c.R) :=
    c.contDiffOn_comp _ (h.contMDiff i)
  have hGeq (n : ℕ) :
      G n = BlowUp.rescaled (F n) (fun i ↦ k n * a n i) S.lam ψ (x n) (ρ n) := by
    funext X
    simp only [hG, BlowUp.rescaled, ext, Finset.mul_sum, hψdef, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc (S.lam i)]; ring
  have hcoeff (q : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ)
      (hq : ContDiffOn ℝ ∞ q (Metric.ball 0 c.R)) :=
    BlowUp.tendstoUniformlyOn_rescaled_coeff (ι := Fin (finrank ℝ E)) c.R_pos hq hx0 hρ0
      (fun n ↦ (hρ n).le) 8
  refine harmonicOnNhd_of_tendsto Metric.isOpen_ball
    (A := fun n ↦ BlowUp.blockMatrix c.A c.J (x n) (ρ n)) (G := G)
    (Eventually.of_forall fun n i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n X hX ↦ ?_)
    hlim.tendstoLocallyUniformlyOn
  · rcases i with i | i <;> rcases j with j | j
    · exact ((c.contDiffOn_A i j).comp (BlowUp.contDiff_affine _ _).contDiffOn
        (hmaps n)).of_le (by exact_mod_cast le_top)
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (c.contDiffOn_J.comp (BlowUp.contDiff_affine _ _).contDiffOn
        (hmaps n)).of_le (by exact_mod_cast le_top)
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rcases i with i | i <;> rcases j with j | j
    · have h1 := (hcoeff _ (c.contDiffOn_A i j)).1
      rw [c.A_zero] at h1
      simpa [BlowUp.blockMatrix, Matrix.one_apply] using h1
    · simpa [BlowUp.blockMatrix] using
        Filter.Tendsto.tendstoUniformlyOn_const (tendsto_const_nhds (f := atTop)) _
    · simpa [BlowUp.blockMatrix] using
        Filter.Tendsto.tendstoUniformlyOn_const (tendsto_const_nhds (f := atTop)) _
    · have h1 := (hcoeff _ c.contDiffOn_J).1
      rw [c.J_zero] at h1
      simpa [BlowUp.blockMatrix] using h1
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rcases i with i | i <;> rcases j with j | j
    · exact (hcoeff _ (c.contDiffOn_A i j)).2
    · simpa [BlowUp.blockMatrix] using
        Filter.Tendsto.tendstoUniformlyOn_const (tendsto_const_nhds (f := atTop)) _
    · simpa [BlowUp.blockMatrix] using
        Filter.Tendsto.tendstoUniformlyOn_const (tendsto_const_nhds (f := atTop)) _
    · exact (hcoeff _ c.contDiffOn_J).2
  · rw [hGeq]
    exact (BlowUp.contDiffOn_rescaled _ _ _ hψ _ _ (hmaps n)).of_le
      (WithTop.coe_le_coe.2 le_top)
  · rw [hGeq]
    refine BlowUp.divForm_rescaled _ _ _ Metric.isOpen_ball hψ c.contDiffOn_A c.contDiffOn_J
      (fun k y hy ↦ ?_) _ _ X (hmaps n hX)
    rw [hψdef]
    simp only [Function.comp_apply]
    rw [c.divForm_comp _ (h.contMDiff k) y hy, h.laplaceBeltrami_eq]
    ring

/-- **Step 5**: the rescaled traces cannot converge uniformly to a function whose zero set is a
null set. -/
theorem false_of_tendsto_trace (h : S.IsLaplace I) (hm : 1 ≤ finrank ℝ E) {δ : ℝ}
    (hδ : 0 < δ) {w₀ : M} (c : AdaptedChart I w₀) {ρ N : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E))} {f : ℕ → M → ℝ} {A : ℕ → Set M}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n ≤ 1) (hx : ∀ n, ‖x n‖ + 16 * ρ n < c.R / 2)
    (hd : ∀ n, dist (c.Θ (x n)) w₀ + ρ n ≤ c.R / 2) (hfc : ∀ n, Continuous (f n))
    (hfw : ∀ n, f n (c.Θ (x n)) ≠ 0) (hA : ∀ n, MeasurableSet (A n))
    (hdens : ∀ n, δ * (riemannianVolume I M).real (Metric.ball (c.Θ (x n)) (ρ n)) ≤
      (riemannianVolume I M).real (A n ∩ Metric.ball (c.Θ (x n)) (ρ n)))
    (hN : ∀ n, 0 < N n) (hNtop : Tendsto N atTop atTop)
    (hbad : ∀ n, N n / (riemannianVolume I M).real (Metric.ball (c.Θ (x n)) (ρ n)) *
      ∫ y in A n ∩ Metric.ball (c.Θ (x n)) (ρ n), f n y ^ 2 ∂riemannianVolume I M <
        f n (c.Θ (x n)) ^ 2)
    {F₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (hF₀ : ContinuousOn F₀ (Metric.closedBall 0 2))
    (hzeros : volume {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 2 |
      F₀ y = 0} = 0)
    (hlim : TendstoUniformlyOn (fun n y ↦ |f n (c.Θ (x n))|⁻¹ * f n (c.Θ (x n + ρ n • y))) F₀
      atTop (Metric.closedBall 0 2)) : False := by
  have hloc := h.isLocalized hm
  obtain ⟨Cv, -, hvol⟩ := hloc.exists_volume_le
  obtain ⟨cv, hcv, hvol'⟩ := hloc.exists_le_volume
  set w : ℕ → M := fun n ↦ c.Θ (x n)
  set Bs : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := fun n ↦
    c.rescaledSet (x n) (ρ n) (A n)
  have hBsm (n : ℕ) : MeasurableSet (Bs n) := c.measurableSet_rescaledSet (hρ n) (hx n) (hA n)
  have hmaps (n : ℕ) := c.mapsTo_add_smul (hρ n) (hx n)
  set W : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun n y ↦ c.J (x n + ρ n • y)
  obtain ⟨Wb, hWb⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (c.R / 2)).exists_bound_of_continuousOn (f := c.J)
    (c.contDiffOn_J.continuousOn.mono
      (Metric.closedBall_subset_ball (by linarith [c.R_pos])))
  have hvolρ (n : ℕ) : 0 < (riemannianVolume I M).real (Metric.ball (w n) (ρ n)) :=
    lt_of_lt_of_le (mul_pos hcv (pow_pos (hρ n) _)) (hvol' _ (hρ n) (hρ1 n) _)
  -- the mass of the rescaled sets is bounded below
  have hWlow (n : ℕ) : δ * cv ≤ ∫ y in Bs n, W n y := by
    have h1 := c.setIntegral_inter_ball_eq (hρ n) (hx n) (hd n) (hA n) (g := fun _ ↦ 1)
      continuous_const
    simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
    refine le_of_mul_le_mul_left ?_ (pow_pos (hρ n) (finrank ℝ E))
    rw [← h1]
    refine le_trans ?_ (hdens n)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    rw [mul_comm]
    exact hvol' _ (hρ n) (hρ1 n) _
  set Fs : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun n y ↦ |f n (w n)|⁻¹ * f n (c.Θ (x n + ρ n • y))
  have hupper (n : ℕ) : ∫ y in Bs n, Fs n y ^ 2 * W n y ≤ Cv / N n :=
    c.setIntegral_rescaledSet_sq_le (hρ n) (hx n) (hd n) (hA n) (hfc n) (hfw n) (hN n)
      (hvolρ n) (hvol _ (hρ n) _) (hbad n)
  have hJ0 (n : ℕ) (y) (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 2) :
      0 ≤ W n y := (c.J_pos _ (hmaps n hy)).le
  refine not_tendsto_setIntegral (ι := Fin (finrank ℝ E)) (R := 2) (c := δ * cv) (W := Wb)
    (mul_pos hδ hcv) (B := Bs) hBsm (fun n ↦ Set.inter_subset_left)
    (w := W) (fun n ↦ ?_) (fun n y hy ↦ ⟨hJ0 n y hy, (le_abs_self _).trans (hWb _ ?_)⟩)
    hWlow (F := Fs) (F₀ := F₀) (fun n ↦ ?_) hF₀ hlim hzeros ?_
  · exact c.contDiffOn_J.continuousOn.comp (by fun_prop) (hmaps _)
  · exact mem_closedBall_zero_iff.2
      (c.norm_add_smul_lt (hρ n) (hx n) (mem_closedBall_zero_iff.1 hy)).le
  · exact continuousOn_const.mul ((hfc _).comp_continuousOn
      (c.continuousOn_Θ.comp (by fun_prop) (hmaps _)))
  · exact squeeze_zero (fun n ↦ setIntegral_nonneg (hBsm _) fun y hy ↦
      mul_nonneg (sq_nonneg _) (hJ0 n y hy.1)) hupper (hNtop.const_div_atTop Cv)

end BlowUp

end CLS
