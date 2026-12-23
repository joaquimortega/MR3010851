/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BL.Manifold.HeatModel

/-!
# Cut-off functions on small balls, with uniform bounds

They are used in the gradient estimate for harmonic functions. The bounds of the gradient and of the
Laplacian do not depend on the centre of the ball.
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

/-- A cut-off function of the ball `B(z, r)`: it is `1` on `B(z, κ r)`, vanishes outside `B(z, r)`,
and its gradient and Laplacian are bounded by `C / r` and `C / r²`. -/
structure IsCutoffAt (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C κ : ℝ) (z : M) (r : ℝ) (η : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ η
  nonneg : ∀ w, 0 ≤ η w
  le_one : ∀ w, η w ≤ 1
  eq_one : ∀ w, dist z w ≤ κ * r → η w = 1
  eq_zero : ∀ w, r ≤ dist z w → η w = 0
  norm_mgradient_le : ∀ w, ‖mgradient I η w‖ ≤ C / r
  abs_laplaceBeltrami_le : ∀ w, |laplaceBeltrami I η w| ≤ C / r ^ 2

omit [I.Boundaryless] [CompactSpace M] [IsRiemannianManifold I M] in
/-- The constants of a cut-off function can be weakened. -/
private theorem IsCutoffAt.mono {C C' κ κ' r : ℝ} {z : M} {η : M → ℝ}
    (h : IsCutoffAt I C κ z r η) (hC : C ≤ C') (hκ : κ' ≤ κ) (hr : 0 < r) :
    IsCutoffAt I C' κ' z r η where
  contMDiff := h.contMDiff
  nonneg := h.nonneg
  le_one := h.le_one
  eq_one w hw := h.eq_one w (hw.trans (mul_le_mul_of_nonneg_right hκ hr.le))
  eq_zero := h.eq_zero
  norm_mgradient_le w :=
    (h.norm_mgradient_le w).trans (div_le_div_of_nonneg_right hC hr.le)
  abs_laplaceBeltrami_le w :=
    (h.abs_laplaceBeltrami_le w).trans (div_le_div_of_nonneg_right hC (sq_nonneg r))

omit [I.Boundaryless] [CompactSpace M] [IsRiemannianManifold I M] in
/-- A function vanishing near `w` has vanishing gradient and Laplacian at `w`. -/
private theorem mgradient_laplaceBeltrami_of_eventuallyEq_zero {η : M → ℝ} {w : M}
    (h : η =ᶠ[𝓝 w] 0) : mgradient I η w = 0 ∧ laplaceBeltrami I η w = 0 := by
  constructor
  · have h0 : mfderiv I 𝓘(ℝ) η w = 0 := by
      rw [h.mfderiv_eq]
      exact mfderiv_const (c := (0 : ℝ))
    have h1 : mvfderiv I η w = 0 := by simp [mvfderiv, h0]
    rw [mgradient_def, h1]
    exact LinearIsometryEquiv.map_zero _
  · exact laplaceBeltrami_eq_zero_of_notMem_tsupport I (notMem_tsupport_iff_eventuallyEq.2 h)

omit [FiniteDimensional ℝ E] in
/-- Derivatives of a dilation of a smooth function. -/
private theorem fderiv_comp_smul_apply (χ : E → ℝ) (s : ℝ) (v e : E) :
    fderiv ℝ (fun u ↦ χ (s • u)) v e = s * fderiv ℝ χ (s • v) e := by
  rw [fderiv_comp_smul]
  simp

omit [FiniteDimensional ℝ E] in
/-- Second derivatives of a dilation of a smooth function. -/
private theorem fderiv_fderiv_comp_smul_apply {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (s : ℝ)
    (v e e' : E) : fderiv ℝ (fun x ↦ fderiv ℝ (fun u ↦ χ (s • u)) x e') v e =
      s * (s * fderiv ℝ (fderiv ℝ χ) (s • v) e e') := by
  have h1 : (fun x ↦ fderiv ℝ (fun u ↦ χ (s • u)) x e') =
      fun x ↦ s * (fun u ↦ fderiv ℝ χ u e') (s • x) :=
    funext fun x ↦ fderiv_comp_smul_apply χ s x e'
  have hd : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (WithTop.coe_le_coe.2 le_top)
  have hd' : Differentiable ℝ (fderiv ℝ χ) := hd.differentiable one_ne_zero
  have h2 : DifferentiableAt ℝ (fun x ↦ fderiv ℝ χ (s • x) e') v :=
    ((hd' (s • v)).comp v (differentiableAt_id.const_smul s)).clm_apply (differentiableAt_const _)
  rw [h1, fderiv_const_mul h2]
  rw [fderiv_comp_smul (f := fun u ↦ fderiv ℝ χ u e') s,
    fderiv_clm_apply (hd' (s • v)) (differentiableAt_const _)]
  simp

omit [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The first and second derivatives, read in the chart, of the lift of a dilated function. -/
private theorem norm_fderiv_chartLift_le {p : M} {x y : E} {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {s c₁ c₂ : ℝ} (hs : 0 ≤ s) (hc₁ : ∀ v, ‖fderiv ℝ χ v‖ ≤ c₁)
    (hc₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ χ) v‖ ≤ c₂) (hx : x ∈ (extChartAt I p).target) :
    ‖fderiv ℝ (BL.chartLift I p y (fun v ↦ χ (s • v)) ∘ (extChartAt I p).symm) x‖ ≤ s * c₁ ∧
      ∀ e e' : E, |fderiv ℝ (fun u ↦
        fderiv ℝ (BL.chartLift I p y (fun v ↦ χ (s • v)) ∘ (extChartAt I p).symm) u e') x e| ≤
          s ^ 2 * (c₂ * ‖e‖ * ‖e'‖) := by
  set F := BL.chartLift I p y (fun v ↦ χ (s • v)) ∘ (extChartAt I p).symm
  set h : E → ℝ := fun v ↦ χ (s • v)
  have hc₁0 : 0 ≤ c₁ := (norm_nonneg _).trans (hc₁ 0)
  have hev : F =ᶠ[𝓝 x] fun u ↦ h (u - y) := BL.chartLift_comp_eventuallyEq hx
  have hfd : ∀ e : E, (fun u ↦ fderiv ℝ F u e) =ᶠ[𝓝 x] fun u ↦ fderiv ℝ h (u - y) e := fun e ↦ by
    filter_upwards [hev.fderiv (𝕜 := ℝ)] with u hu
    rw [hu, fderiv_comp_sub]
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs hc₁0) fun e ↦ ?_
    rw [(hfd e).eq_of_nhds, fderiv_comp_smul_apply χ, norm_mul, Real.norm_of_nonneg hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (hc₁ _) e) hs
  · intro e e'
    rw [(hfd e').fderiv_eq, fderiv_comp_sub (f := fun u ↦ fderiv ℝ h u e'),
      fderiv_fderiv_comp_smul_apply hχ, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg s),
      ← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    gcongr
    exact hc₂ _

omit [CompactSpace M] in
variable (I) in
/-- Cut-off functions with uniform bounds exist near each point. -/
private theorem exists_isCutoffAt_nhds (p : M) : ∃ U ∈ 𝓝 p, ∃ C κ r₀ : ℝ, 0 < C ∧ 0 < κ ∧
    κ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ z ∈ U, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ η : M → ℝ, IsCutoffAt I C κ z r η := by
  set ψ := extChartAt I p
  set x₀ := ψ p
  set bs := finBasis ℝ E
  obtain ⟨R₁, D₀, hR₁, hD₀, ht₁, hdist⟩ := BL.exists_dist_chart (I := I) p
  obtain ⟨R₂, C₁, hR₂, hC₁, -, hgrad⟩ := BL.exists_norm_mgradient_le_chart (I := I) p
  obtain ⟨b, hb, hlap⟩ := BL.exists_laplaceBeltrami_chart (I := I) p
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hsub₁ : Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ R₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsub₂ : Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ R₂ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have htarget : Metric.closedBall x₀ R ⊆ ψ.target := hsub₁.trans ht₁
  -- the coefficients of the Laplacian are bounded
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  set a : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ := fun i j x ↦
    Riemannian.Tensor.chartInvGramMatrix (I := I) p (ψ.symm x) i j
  have hac : ∀ i j, ContinuousOn (a i j) ψ.target := fun i j ↦
    (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p i j).continuousOn
      |>.comp (continuousOn_extChartAt_symm p)
        fun _ hx ↦ BL.extChartAt_symm_mem_baseSet p hx
  have hGc : ContinuousOn (fun x ↦ (∑ i, ∑ j, |a i j x|) + ∑ j, |b x j|) ψ.target :=
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ (hac i j).abs).add
      (continuousOn_finsetSum _ fun j _ ↦ (continuousOn_pi.1 hb j).abs)
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn (hGc.mono htarget)
  -- the model cut-off function
  obtain ⟨χ, hχ⟩ := BL.exists_isChartCutoff (E := E) (r := 1 / 2) (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.contDiff.fderiv_right (WithTop.coe_le_coe.2 le_top)
  obtain ⟨c₁, hc₁⟩ := (hd1.continuous).bounded_above_of_compact_support
    (hχ.compactSupport.fderiv ℝ)
  obtain ⟨c₂, hc₂⟩ := (hd1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hχ.compactSupport.fderiv ℝ).fderiv ℝ)
  have hc₁0 : 0 ≤ c₁ := (norm_nonneg _).trans (hc₁ 0)
  have hc₂0 : 0 ≤ c₂ := (norm_nonneg _).trans (hc₂ 0)
  set β : ℝ := ∑ i, ‖bs i‖
  have : 0 ≤ β := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbβ : ∀ i, ‖bs i‖ ≤ β := fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖bs i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x₀ (Metric.mem_closedBall_self hR.le))
  -- the neighbourhood of `p`
  have hD : 0 < D₀ := one_pos.trans_le hD₀
  have hopen : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.ball x₀ (R / 2)) :=
    isOpen_extChartAt_preimage' p Metric.isOpen_ball
  have hpW : p ∈ ψ.source ∩ ψ ⁻¹' Metric.ball x₀ (R / 2) :=
    ⟨mem_extChartAt_source p, Metric.mem_ball_self (half_pos hR)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen p hpW
  set κ : ℝ := min (δ / 4) (1 / (4 * D₀ ^ 2))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ < 1 := by
    refine (min_le_right _ _).trans_lt ?_
    rw [div_lt_one (by positivity)]
    nlinarith
  set A₁ : ℝ := C₁ * (2 * D₀ * c₁) with hA₁
  set A₂ : ℝ := K * ((2 * D₀) ^ 2 * (c₂ * β * β)) + K * (2 * D₀ * (c₁ * β)) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨Metric.ball p (δ / 2), Metric.ball_mem_nhds p (half_pos hδ), A₁ + A₂ + 1, κ,
    min 1 (R / 2), by positivity, hκ, hκ1, lt_min one_pos (half_pos hR), min_le_left _ _,
    fun z hz r hr hrr ↦ ?_⟩
  have hr1 : r ≤ 1 := hrr.trans (min_le_left _ _)
  have hrR : r ≤ R / 2 := hrr.trans (min_le_right _ _)
  have hzW := hball (Metric.ball_subset_ball (half_le_self hδ.le) hz)
  set y := ψ z with hy
  have hyx : dist y x₀ < R / 2 := hzW.2
  set s : ℝ := 2 * D₀ / r with hs
  have hs0 : 0 < s := by positivity
  set ρ : ℝ := r / (2 * D₀) with hρ
  have hρr : ρ ≤ r / 2 := by
    rw [hρ]
    gcongr
    linarith
  have hsρ : s * ρ = 1 := by
    rw [hs, hρ]
    field_simp
  have hyρ : Metric.closedBall y ρ ⊆ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall' (by linarith)
  set h : E → ℝ := fun v ↦ χ (s • v) with hh
  have hhc : ContDiff ℝ ∞ h := hχ.contDiff.comp (contDiff_id.const_smul s)
  have hh0 : ∀ v, ρ < ‖v‖ → h v = 0 := fun v hv ↦ by
    refine hχ.eq_zero _ ?_
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    have := mul_lt_mul_of_pos_left hv hs0
    linarith
  set η := BL.chartLift I p y h with hη
  have hηs : ContMDiff I 𝓘(ℝ) ∞ η := BL.contMDiff_chartLift (hyρ.trans htarget) hh0 hhc
  have hηv : ∀ w, η w = 0 ∨ ∃ v, η w = χ v := fun w ↦ by
    by_cases hw : w ∈ ψ.source
    · exact Or.inr ⟨s • (ψ w - y), Set.indicator_of_mem hw _⟩
    · exact Or.inl (Set.indicator_of_notMem hw _)
  -- the derivatives
  have hder : ∀ w, ‖mgradient I η w‖ ≤ A₁ / r ∧ |laplaceBeltrami I η w| ≤ A₂ / r ^ 2 := by
    intro w
    by_cases hw : w ∈ ψ.symm '' Metric.closedBall y ρ
    swap
    · obtain ⟨e1, e2⟩ := mgradient_laplaceBeltrami_of_eventuallyEq_zero (I := I)
        (BL.chartLift_eventuallyEq_zero hh0 hw
          (BL.isClosed_image_closedBall (hyρ.trans htarget)))
      rw [e1, e2, norm_zero, abs_zero]
      exact ⟨by positivity, by positivity⟩
    obtain ⟨x, hx, rfl⟩ := hw
    have hxR := hyρ hx
    have hxt := htarget hxR
    obtain ⟨hD1, hD2⟩ := norm_fderiv_chartLift_le (I := I) (p := p) (y := y) hχ.contDiff hs0.le
      hc₁ hc₂ hxt
    constructor
    · refine (hgrad x (hsub₂ hxR) η (hηs.mdifferentiableAt (by simp))).trans ?_
      refine (mul_le_mul_of_nonneg_left hD1 hC₁.le).trans_eq ?_
      rw [hA₁, hs]
      ring
    · rw [hlap x hxt η (hηs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      have hb1 : ∀ i, |fderiv ℝ (η ∘ ψ.symm) x (bs i)| ≤ s * (c₁ * β) := fun i ↦ by
        refine (ContinuousLinearMap.le_of_opNorm_le _ hD1 _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbβ i) hc₁0) hs0.le
      have hb2 : ∀ i j, |fderiv ℝ (fun u ↦ fderiv ℝ (η ∘ ψ.symm) u (bs j)) x (bs i)| ≤
          s ^ 2 * (c₂ * β * β) := fun i j ↦
        (hD2 _ _).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (hbβ i) hc₂0) (hbβ j)
            (norm_nonneg _) (by positivity)) (sq_nonneg s))
      have hKx := (le_abs_self _).trans (hK x hxR)
      have haK : ∑ i, ∑ j, |a i j x| ≤ K :=
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans hKx
      have hbK : ∑ j, |b x j| ≤ K :=
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans hKx
      have hS2 : |∑ i, ∑ j, a i j x *
          fderiv ℝ (fun u ↦ fderiv ℝ (η ∘ ψ.symm) u (bs j)) x (bs i)| ≤
            K * (s ^ 2 * (c₂ * β * β)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right haK (by positivity))
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb2 i j) (abs_nonneg _)
      have hS1 : |∑ j, b x j * fderiv ℝ (η ∘ ψ.symm) x (bs j)| ≤ K * (s * (c₁ * β)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hbK (by positivity))
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb1 j) (abs_nonneg _)
      refine (abs_add_le _ _).trans ((add_le_add hS2 hS1).trans ?_)
      have hsr : s ≤ 2 * D₀ / r ^ 2 := by
        rw [hs]
        gcongr
        exact pow_le_of_le_one hr.le hr1 two_ne_zero
      have e : A₂ / r ^ 2 = K * (s ^ 2 * (c₂ * β * β)) + K * (2 * D₀ / r ^ 2 * (c₁ * β)) := by
        rw [hA₂, hs]
        ring
      rw [e]
      gcongr
  refine ⟨η, ⟨hηs, fun w ↦ ?_, fun w ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w ↦ ?_,
    fun w ↦ ?_⟩⟩
  · obtain h0 | ⟨v, hv⟩ := hηv w
    · exact h0.ge
    · exact hv ▸ hχ.nonneg v
  · obtain h0 | ⟨v, hv⟩ := hηv w
    · exact h0.le.trans zero_le_one
    · exact hv ▸ hχ.le_one v
  · have hzw : dist z w < δ / 2 := by
      have : κ * r ≤ δ / 4 := (mul_le_of_le_one_right hκ.le hr1).trans (min_le_left _ _)
      linarith
    have hpw : w ∈ Metric.ball p δ := by
      rw [Metric.mem_ball]
      have := dist_triangle_left w p z
      rw [Metric.mem_ball] at hz
      linarith
    have hwW := hball hpw
    have hwR : ψ w ∈ Metric.closedBall x₀ R :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR.le) hwW.2)
    have hyR : y ∈ Metric.closedBall x₀ R := Metric.mem_closedBall.2 (by linarith)
    have hlow := (hdist y (hsub₁ hyR) (ψ w) (hsub₁ hwR)).1
    rw [hy, ψ.left_inv hzW.1, ψ.left_inv hwW.1, ← hy, inv_mul_le_iff₀ hD, norm_sub_rev] at hlow
    have hnorm : ‖ψ w - y‖ ≤ r / (4 * D₀) := by
      refine hlow.trans ((mul_le_mul_of_nonneg_left hw hD.le).trans ?_)
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le) hD.le).trans_eq ?_
      field_simp
    refine (Set.indicator_of_mem hwW.1 _).trans (hχ.eq_one _ ?_)
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    refine (mul_le_mul_of_nonneg_left hnorm hs0.le).trans_eq ?_
    rw [hs]
    field_simp
    norm_num
  · by_contra h0
    obtain ⟨hws, hwb⟩ := BL.mem_of_chartLift_ne_zero hh0 h0
    have hyR : y ∈ Metric.closedBall x₀ R := Metric.mem_closedBall.2 (by linarith)
    have hup := (hdist y (hsub₁ hyR) (ψ w) (hsub₁ (hyρ hwb))).2
    rw [hy, ψ.left_inv hzW.1, ψ.left_inv hws, ← hy, norm_sub_rev, ← dist_eq_norm] at hup
    have : D₀ * ρ = r / 2 := by
      rw [hρ]
      field_simp
    have := hup.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hwb) hD.le)
    linarith
  · exact (hder w).1.trans (div_le_div_of_nonneg_right (by linarith) hr.le)
  · exact (hder w).2.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r))

variable (I M) in
/-- Cut-off functions exist for all the balls of radius at most `1`, with the same constants. -/
theorem exists_isCutoffAt : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ < 1 ∧ ∀ (z : M) (r : ℝ), 0 < r → r ≤ 1 →
    ∃ η : M → ℝ, IsCutoffAt I C κ z r η := by
  have key : ∃ C κ r₀ : ℝ, 0 < C ∧ 0 < κ ∧ κ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ z ∈ (Set.univ : Set M), ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ η : M → ℝ, IsCutoffAt I C κ z r η := by
    refine isCompact_univ.induction_on (p := fun U : Set M ↦ ∃ C κ r₀ : ℝ, 0 < C ∧ 0 < κ ∧
      κ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ z ∈ U, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ η : M → ℝ, IsCutoffAt I C κ z r η) ?_ ?_ ?_ ?_
    · exact ⟨1, 1 / 2, 1, one_pos, by norm_num, by norm_num, one_pos, le_rfl,
        fun z hz ↦ hz.elim⟩
    · rintro s t hst ⟨C, κ, r₀, hC, hκ, hκ1, hr₀, hr₀1, h⟩
      exact ⟨C, κ, r₀, hC, hκ, hκ1, hr₀, hr₀1, fun z hz ↦ h z (hst hz)⟩
    · rintro s t ⟨C, κ, r₀, hC, hκ, hκ1, hr₀, hr₀1, h⟩ ⟨C', κ', r₀', -, hκ', -, hr₀', -, h'⟩
      refine ⟨max C C', min κ κ', min r₀ r₀', lt_max_of_lt_left hC, lt_min hκ hκ',
        (min_le_left _ _).trans_lt hκ1, lt_min hr₀ hr₀', (min_le_left _ _).trans hr₀1,
        fun z hz r hr hrr ↦ ?_⟩
      obtain hz | hz := hz
      · obtain ⟨η, hη⟩ := h z hz r hr (hrr.trans (min_le_left _ _))
        exact ⟨η, hη.mono (le_max_left _ _) (min_le_left _ _) hr⟩
      · obtain ⟨η, hη⟩ := h' z hz r hr (hrr.trans (min_le_right _ _))
        exact ⟨η, hη.mono (le_max_right _ _) (min_le_right _ _) hr⟩
    · intro p _
      obtain ⟨U, hU, h⟩ := exists_isCutoffAt_nhds I p
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  obtain ⟨C, κ, r₀, hC, hκ, hκ1, hr₀, hr₀1, h⟩ := key
  have hC' : C ≤ C / r₀ ^ 2 := le_div_self hC.le (by positivity) (pow_le_one₀ hr₀.le hr₀1)
  refine ⟨C / r₀ ^ 2, κ * r₀, by positivity, mul_pos hκ hr₀,
    (mul_le_of_le_one_right hκ.le hr₀1).trans_lt hκ1, fun z r hr hr1 ↦ ?_⟩
  obtain hrr | hrr := le_or_gt r r₀
  · obtain ⟨η, hη⟩ := h z (Set.mem_univ z) r hr hrr
    exact ⟨η, hη.mono hC' (mul_le_of_le_one_right hκ.le hr₀1) hr⟩
  obtain ⟨η, hη⟩ := h z (Set.mem_univ z) r₀ hr₀ le_rfl
  refine ⟨η, ⟨hη.contMDiff, hη.nonneg, hη.le_one, fun w hw ↦ hη.eq_one w (hw.trans ?_),
    fun w hw ↦ hη.eq_zero w (hrr.le.trans hw), fun w ↦ (hη.norm_mgradient_le w).trans ?_,
    fun w ↦ (hη.abs_laplaceBeltrami_le w).trans ?_⟩⟩
  · exact mul_le_of_le_one_right (mul_nonneg hκ.le hr₀.le) hr1
  · have h1 : C / r₀ ≤ C / r₀ ^ 2 :=
      div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_of_le_one hr₀.le hr₀1 two_ne_zero)
    exact h1.trans (le_div_self (by positivity) hr hr1)
  · exact le_div_self (by positivity) (by positivity) (pow_le_one₀ hr.le hr1)

end CLS
