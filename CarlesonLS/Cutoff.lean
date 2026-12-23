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

/-- A model cut-off function on `E`, `1` on the ball of radius `1/2` and `0` outside the unit ball,
with bounds of its first two derivatives. -/
private theorem exists_isChartCutoff_bounds : ∃ (χ : E → ℝ) (c₁ c₂ : ℝ),
    BL.IsChartCutoff (1 / 2) χ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (∀ v, ‖fderiv ℝ χ v‖ ≤ c₁) ∧
      ∀ v, ‖fderiv ℝ (fderiv ℝ χ) v‖ ≤ c₂ := by
  obtain ⟨χ, hχ⟩ := BL.exists_isChartCutoff (E := E) (r := 1 / 2) (by norm_num)
  have hd : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.contDiff.fderiv_right (WithTop.coe_le_coe.2 le_top)
  obtain ⟨c₁, hc₁⟩ := hd.continuous.bounded_above_of_compact_support (hχ.compactSupport.fderiv ℝ)
  obtain ⟨c₂, hc₂⟩ := (hd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hχ.compactSupport.fderiv ℝ).fderiv ℝ)
  exact ⟨χ, c₁, c₂, hχ, (norm_nonneg _).trans (hc₁ 0), (norm_nonneg _).trans (hc₂ 0), hc₁, hc₂⟩

omit [CompactSpace M] [IsRiemannianManifold I M] in
/-- Near `p`, bounds of the first and second derivatives of a function read in the chart give
bounds of its gradient and of its Laplacian. -/
private theorem exists_bounds_of_chart (p : M) : ∃ R C₁ K : ℝ, 0 < R ∧ 0 < C₁ ∧ 0 ≤ K ∧
    ∀ x ∈ Metric.closedBall (extChartAt I p p) R, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ d₁ d₂ : ℝ, 0 ≤ d₂ → ‖fderiv ℝ (f ∘ (extChartAt I p).symm) x‖ ≤ d₁ →
        (∀ e e' : E, |fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) u e') x e| ≤
          d₂ * ‖e‖ * ‖e'‖) →
        ‖mgradient I f ((extChartAt I p).symm x)‖ ≤ C₁ * d₁ ∧
          |laplaceBeltrami I f ((extChartAt I p).symm x)| ≤ K * (d₂ + d₁) := by
  set ψ := extChartAt I p
  set x₀ := ψ p
  set bs := finBasis ℝ E
  obtain ⟨R, C₁, hR, hC₁, htarget, hgrad⟩ := BL.exists_norm_mgradient_le_chart (I := I) p
  obtain ⟨b, hb, hlap⟩ := BL.exists_laplaceBeltrami_chart (I := I) p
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
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x₀ (Metric.mem_closedBall_self hR.le))
  set β : ℝ := ∑ i, ‖bs i‖
  have : 0 ≤ β := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbβ : ∀ i, ‖bs i‖ ≤ β := fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖bs i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  refine ⟨R, C₁, K * (β ^ 2 + β), hR, hC₁, by positivity, fun x hx f hf d₁ d₂ hd₂ h1 h2 ↦ ?_⟩
  have hxt := htarget hx
  have hd₁ : 0 ≤ d₁ := (norm_nonneg _).trans h1
  refine ⟨(hgrad x hx f (hf.mdifferentiableAt (by simp))).trans
    (mul_le_mul_of_nonneg_left h1 hC₁.le), ?_⟩
  rw [hlap x hxt f (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
  have hb1 : ∀ i, |fderiv ℝ (f ∘ ψ.symm) x (bs i)| ≤ d₁ * β := fun i ↦
    (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans (mul_le_mul_of_nonneg_left (hbβ i) hd₁)
  have hb2 : ∀ i j, |fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ ψ.symm) u (bs j)) x (bs i)| ≤
      d₂ * β * β := fun i j ↦
    (h2 _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hbβ i) hd₂) (hbβ j)
      (norm_nonneg _) (by positivity))
  have hKx := (le_abs_self _).trans (hK x hx)
  have haK : ∑ i, ∑ j, |a i j x| ≤ K :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans hKx
  have hbK : ∑ j, |b x j| ≤ K :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans hKx
  have hS2 : |∑ i, ∑ j, a i j x *
      fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ ψ.symm) u (bs j)) x (bs i)| ≤ K * (d₂ * β * β) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right haK (by positivity))
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb2 i j) (abs_nonneg _)
  have hS1 : |∑ j, b x j * fderiv ℝ (f ∘ ψ.symm) x (bs j)| ≤ K * (d₁ * β) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hbK (by positivity))
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb1 j) (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add hS2 hS1).trans ?_)
  have : 0 ≤ K * β ^ 2 * d₁ + K * β * d₂ := by positivity
  linear_combination this

omit [CompactSpace M] [IsRiemannianManifold I M] in
/-- The gradient and the Laplacian of the dilation by `s` of the model cut-off, read in the chart
at `p` and centred at `y`, are of order `s` and `s² + s`. -/
private theorem bounds_chartLift_dilation {p : M} {y : E} {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {R C₁ K s ρ c₁ c₂ : ℝ} (hC₁ : 0 < C₁) (hK : 0 ≤ K) (hs : 0 ≤ s) (hc₁0 : 0 ≤ c₁)
    (hc₂0 : 0 ≤ c₂) (hc₁ : ∀ v, ‖fderiv ℝ χ v‖ ≤ c₁)
    (hc₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ χ) v‖ ≤ c₂)
    (hchart : ∀ x ∈ Metric.closedBall (extChartAt I p p) R, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ d₁ d₂ : ℝ, 0 ≤ d₂ → ‖fderiv ℝ (f ∘ (extChartAt I p).symm) x‖ ≤ d₁ →
        (∀ e e' : E, |fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) u e') x e| ≤
          d₂ * ‖e‖ * ‖e'‖) →
        ‖mgradient I f ((extChartAt I p).symm x)‖ ≤ C₁ * d₁ ∧
          |laplaceBeltrami I f ((extChartAt I p).symm x)| ≤ K * (d₂ + d₁))
    (hyρ : Metric.closedBall y ρ ⊆ Metric.closedBall (extChartAt I p p) R)
    (htarget : Metric.closedBall y ρ ⊆ (extChartAt I p).target)
    (hh0 : ∀ v, ρ < ‖v‖ → χ (s • v) = 0) (w : M) :
    ‖mgradient I (BL.chartLift I p y fun v ↦ χ (s • v)) w‖ ≤ C₁ * (s * c₁) ∧
      |laplaceBeltrami I (BL.chartLift I p y fun v ↦ χ (s • v)) w| ≤
        K * (s ^ 2 * c₂ + s * c₁) := by
  set η := BL.chartLift I p y fun v ↦ χ (s • v)
  have hηs : ContMDiff I 𝓘(ℝ) ∞ η :=
    BL.contMDiff_chartLift htarget hh0 (hχ.comp (contDiff_id.const_smul s))
  by_cases hw : w ∈ (extChartAt I p).symm '' Metric.closedBall y ρ
  swap
  · have h0 : w ∉ tsupport η := notMem_tsupport_iff_eventuallyEq.2
      (BL.chartLift_eventuallyEq_zero hh0 hw (BL.isClosed_image_closedBall htarget))
    rw [mgradient_eq_zero_of_notMem_tsupport h0, laplaceBeltrami_eq_zero_of_notMem_tsupport I h0,
      norm_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨hD1, hD2⟩ := norm_fderiv_chartLift_le (I := I) (p := p) (y := y) hχ hs hc₁ hc₂
    (htarget hx)
  exact hchart x (hyρ hx) η hηs (s * c₁) (s ^ 2 * c₂) (by positivity) hD1
    fun e e' ↦ (hD2 e e').trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
/-- The dilation by `2D/r` of the model cut-off is supported in the ball of radius `r/(2D)`. -/
private theorem dilation_eq_zero {χ : E → ℝ} (hχ : BL.IsChartCutoff (1 / 2) χ) {D r : ℝ}
    (hD : 0 < D) (hr : 0 < r) {v : E} (hv : r / (2 * D) < ‖v‖) : χ ((2 * D / r) • v) = 0 := by
  have hs0 : 0 < 2 * D / r := by positivity
  refine hχ.eq_zero _ ?_
  rw [norm_smul, Real.norm_of_nonneg hs0.le]
  have := mul_lt_mul_of_pos_left hv hs0
  rw [show 2 * D / r * (r / (2 * D)) = 1 by field_simp] at this
  linarith

omit [CompactSpace M] [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
  [IsManifold I ∞ M] in
/-- The cut-off of radius `r` centred at `z` is `1` on the ball of radius `r/(4D²)`, if the chart
expands distances by at most `D`. -/
private theorem chartLift_dilation_eq_one {χ : E → ℝ} (hχ : BL.IsChartCutoff (1 / 2) χ)
    {p z w : M} {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (hw : w ∈ (extChartAt I p).source)
    (hlow : D⁻¹ * ‖extChartAt I p z - extChartAt I p w‖ ≤ dist z w)
    (hzw : dist z w ≤ 1 / (4 * D ^ 2) * r) :
    BL.chartLift I p (extChartAt I p z) (fun v ↦ χ ((2 * D / r) • v)) w = 1 := by
  have hs0 : 0 < 2 * D / r := by positivity
  rw [inv_mul_le_iff₀ hD, norm_sub_rev] at hlow
  have hnorm : ‖extChartAt I p w - extChartAt I p z‖ ≤ r / (4 * D) :=
    hlow.trans ((mul_le_mul_of_nonneg_left hzw hD.le).trans_eq (by field_simp))
  refine (Set.indicator_of_mem hw _).trans (hχ.eq_one _ ?_)
  rw [norm_smul, Real.norm_of_nonneg hs0.le]
  refine (mul_le_mul_of_nonneg_left hnorm hs0.le).trans_eq ?_
  field_simp
  norm_num

omit [CompactSpace M] [FiniteDimensional ℝ E] [IsRiemannianManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
  [IsManifold I ∞ M] in
/-- A function `h` supported in the ball of radius `ρ`, lifted to the chart centred at `z`, vanishes
at distance at least `r` from `z`, if `D ρ < r` and the chart expands distances by at most `D`. -/
private theorem chartLift_dilation_eq_zero {h : E → ℝ} {p z w : M} {D ρ r : ℝ} (hD : 0 < D)
    (hz : z ∈ (extChartAt I p).source) (hh : ∀ v, ρ < ‖v‖ → h v = 0)
    (hup : ∀ x ∈ Metric.closedBall (extChartAt I p z) ρ,
      dist ((extChartAt I p).symm (extChartAt I p z)) ((extChartAt I p).symm x) ≤
        D * ‖extChartAt I p z - x‖)
    (hρ : D * ρ < r) (hzw : r ≤ dist z w) :
    BL.chartLift I p (extChartAt I p z) h w = 0 := by
  by_contra h0
  obtain ⟨hws, hwb⟩ := BL.mem_of_chartLift_ne_zero hh h0
  have h1 := hup _ hwb
  rw [(extChartAt I p).left_inv hz, (extChartAt I p).left_inv hws, norm_sub_rev,
    ← dist_eq_norm] at h1
  have := h1.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hwb) hD.le)
  linarith

omit [CompactSpace M] in
variable (I) in
/-- Cut-off functions with uniform bounds exist near each point. -/
private theorem exists_isCutoffAt_nhds (p : M) : ∃ U ∈ 𝓝 p, ∃ C κ r₀ : ℝ, 0 < C ∧ 0 < κ ∧
    κ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ z ∈ U, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ η : M → ℝ, IsCutoffAt I C κ z r η := by
  set ψ := extChartAt I p
  set x₀ := ψ p
  obtain ⟨R₁, D₀, hR₁, hD₀, ht₁, hdist⟩ := BL.exists_dist_chart (I := I) p
  obtain ⟨R₂, C₁, K, hR₂, hC₁, hK0, hchart⟩ := exists_bounds_of_chart (I := I) p
  obtain ⟨χ, c₁, c₂, hχ, hc₁0, hc₂0, hc₁, hc₂⟩ := exists_isChartCutoff_bounds (E := E)
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hsub₁ : Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ R₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsub₂ : Metric.closedBall x₀ R ⊆ Metric.closedBall x₀ R₂ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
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
  set A₂ : ℝ := K * ((2 * D₀) ^ 2 * c₂ + 2 * D₀ * c₁) with hA₂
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
  have hyR : y ∈ Metric.closedBall x₀ R := Metric.mem_closedBall.2 (by linarith)
  set s : ℝ := 2 * D₀ / r with hs
  have hs0 : 0 < s := by positivity
  set ρ : ℝ := r / (2 * D₀) with hρ
  have hρr : ρ ≤ r / 2 := by
    rw [hρ]
    gcongr
    linarith
  have hyρ : Metric.closedBall y ρ ⊆ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall' (by linarith)
  have htarget : Metric.closedBall y ρ ⊆ ψ.target := hyρ.trans (hsub₁.trans ht₁)
  have hh0 : ∀ v, ρ < ‖v‖ → χ (s • v) = 0 := fun v hv ↦ dilation_eq_zero hχ hD hr hv
  set η := BL.chartLift I p y fun v ↦ χ (s • v) with hη
  have hηs : ContMDiff I 𝓘(ℝ) ∞ η :=
    BL.contMDiff_chartLift htarget hh0 (hχ.contDiff.comp (contDiff_id.const_smul s))
  have hηv : ∀ w, η w = 0 ∨ ∃ v, η w = χ v := fun w ↦ by
    by_cases hw : w ∈ ψ.source
    · exact Or.inr ⟨s • (ψ w - y), Set.indicator_of_mem hw _⟩
    · exact Or.inl (Set.indicator_of_notMem hw _)
  have hder := bounds_chartLift_dilation (I := I) (p := p) (y := y) hχ.contDiff hC₁ hK0 hs0.le
    hc₁0 hc₂0 hc₁ hc₂ hchart (hyρ.trans hsub₂) htarget hh0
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
    have hlow := (hdist y (hsub₁ hyR) (ψ w) (hsub₁ hwR)).1
    rw [hy, ψ.left_inv hzW.1, ψ.left_inv hwW.1] at hlow
    exact chartLift_dilation_eq_one hχ hD hr hwW.1 hlow
      (hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le))
  · have h2 : D₀ * (r / (2 * D₀)) = r / 2 := by field_simp
    exact chartLift_dilation_eq_zero hD hzW.1 hh0 (fun x hx ↦ (hdist y (hsub₁ hyR) x
      (hsub₁ (hyρ hx))).2) (by rw [← hρ] at h2; linarith) hw
  · have e : C₁ * (s * c₁) = A₁ / r := by
      rw [hA₁, hs]
      ring
    exact ((hder w).1.trans_eq e).trans (div_le_div_of_nonneg_right (by linarith) hr.le)
  · have hsr : s ≤ 2 * D₀ / r ^ 2 := by
      rw [hs]
      gcongr
      exact pow_le_of_le_one hr.le hr1 two_ne_zero
    have e : A₂ / r ^ 2 = K * (s ^ 2 * c₂ + 2 * D₀ / r ^ 2 * c₁) := by
      rw [hA₂, hs]
      ring
    have h2 : K * (s ^ 2 * c₂ + s * c₁) ≤ A₂ / r ^ 2 := by
      rw [e]
      gcongr
    exact ((hder w).2.trans h2).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r))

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
