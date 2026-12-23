/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Cutoff
public import CarlesonLS.Extension
public import CarlesonLS.BL.Manifold.Chart
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# The gradient estimate for harmonic functions (the theorem of Schoen and Yau, (3.3))

The paper quotes the theorem of Schoen and Yau for harmonic functions on a ball of a complete
manifold with Ricci curvature bounded below. It is applied to the harmonic extensions, in `M × ℝ`
(Remark 3.2). Here this case is proved, for the cylinders `B(z, ρ) × (t - ρ, t + ρ)`, by the method
of Bernstein: Bochner's formula and the maximum principle for `η² |∇h|² + A h²`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Calculus on the line and at a maximum -/

/-- The second derivative test at a local maximum. -/
private theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hmin : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 x] fun _ ↦ f x := by
    filter_upwards [h, hmin] with y h1 h2 using le_antisymm h1 h2
  have h0 : deriv (deriv f) x = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact hpos.ne' h0

/-- The inequality at an interior maximum of Bernstein's function, in real numbers. -/
private theorem bernstein_ineq {ρ k r u B K D c A₀ DP G L Z : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hk : 0 < k) (hk1 : k ≤ 1) (hr : 0 ≤ r) (hu : |u| ≤ B) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : 0 ≤ c) (hA : 2 * K + 8 * D ^ 2 + c < A₀) (hDP : -(2 * K * r ^ 2) ≤ DP)
    (hG : G ≤ 4 * D ^ 2 * k ^ 2 / ρ ^ 2) (hL : |L| ≤ c / ρ ^ 2) (hZ : |Z| ≤ 2 * D * k * r / ρ)
    (h : k ^ 4 * DP - 2 * r ^ 2 * G - 4 * (A₀ / ρ ^ 2) * u * Z + k ^ 2 * r ^ 2 * L
      + 2 * (A₀ / ρ ^ 2) * k ^ 2 * r ^ 2 ≤ 0) :
    k ^ 2 * r ^ 2 + A₀ / ρ ^ 2 * u ^ 2 ≤ (64 * D ^ 2 + A₀) * (B / ρ) ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hu
  have hA0 : 0 < A₀ := lt_of_le_of_lt (by positivity) hA
  set A := A₀ / ρ ^ 2 with hAdef
  have hApos : 0 < A := by positivity
  have h1 : -(2 * K * (k ^ 2 * r ^ 2) / ρ ^ 2) ≤ k ^ 4 * DP := by
    have h11 : k ^ 4 ≤ k ^ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc k ^ 4 * ρ ^ 2 ≤ k ^ 4 * 1 := by gcongr; exact pow_le_one₀ hρ.le hρ1
        _ ≤ k ^ 2 := by rw [mul_one]; exact pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    calc -(2 * K * (k ^ 2 * r ^ 2) / ρ ^ 2) = k ^ 2 / ρ ^ 2 * -(2 * K * r ^ 2) := by ring
      _ ≤ k ^ 4 * -(2 * K * r ^ 2) :=
          mul_le_mul_of_nonpos_right h11 (neg_nonpos.2 (by positivity))
      _ ≤ k ^ 4 * DP := by gcongr
  have h2 : 2 * r ^ 2 * G ≤ 8 * D ^ 2 * (k ^ 2 * r ^ 2) / ρ ^ 2 := by
    calc 2 * r ^ 2 * G ≤ 2 * r ^ 2 * (4 * D ^ 2 * k ^ 2 / ρ ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : 4 * A * u * Z ≤ A * (8 * D * B / ρ * (k * r)) := by
    have : u * Z ≤ B * (2 * D * k * r / ρ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hu hZ (abs_nonneg _) hB
    calc 4 * A * u * Z = 4 * A * (u * Z) := by ring
      _ ≤ 4 * A * (B * (2 * D * k * r / ρ)) := by gcongr
      _ = _ := by ring
  have h4 : -(c * (k ^ 2 * r ^ 2) / ρ ^ 2) ≤ k ^ 2 * r ^ 2 * L := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hL) (by positivity : 0 ≤ k ^ 2 * r ^ 2)
    calc -(c * (k ^ 2 * r ^ 2) / ρ ^ 2) = k ^ 2 * r ^ 2 * -(c / ρ ^ 2) := by ring
      _ ≤ _ := this
  have h5 : (2 * K + 8 * D ^ 2 + c) * (k ^ 2 * r ^ 2) / ρ ^ 2 ≤ A * (k * r) ^ 2 := by
    calc (2 * K + 8 * D ^ 2 + c) * (k ^ 2 * r ^ 2) / ρ ^ 2 ≤ A₀ * (k ^ 2 * r ^ 2) / ρ ^ 2 := by
          gcongr
      _ = A * (k * r) ^ 2 := by rw [hAdef]; ring
  have h6 : A * (k * r) ^ 2 ≤ A * (8 * D * B / ρ * (k * r)) := by
    have e : (2 * K + 8 * D ^ 2 + c) * (k ^ 2 * r ^ 2) / ρ ^ 2 =
        2 * K * (k ^ 2 * r ^ 2) / ρ ^ 2 + 8 * D ^ 2 * (k ^ 2 * r ^ 2) / ρ ^ 2
          + c * (k ^ 2 * r ^ 2) / ρ ^ 2 := by ring
    have : 2 * A * k ^ 2 * r ^ 2 = 2 * (A * (k * r) ^ 2) := by ring
    linarith
  have h7 : k * r ≤ 8 * D * B / ρ := by
    have h8 := le_of_mul_le_mul_left h6 hApos
    rcases eq_or_lt_of_le (mul_nonneg hk.le hr) with h0 | h0
    · rw [← h0]; positivity
    · rw [sq] at h8
      exact le_of_mul_le_mul_right h8 h0
  have h9 : (k * r) ^ 2 ≤ (8 * D * B / ρ) ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
  have h10 : u ^ 2 ≤ B ^ 2 := sq_le_sq' (neg_le_of_abs_le hu) (le_of_abs_le hu)
  calc k ^ 2 * r ^ 2 + A * u ^ 2 = (k * r) ^ 2 + A * u ^ 2 := by ring
    _ ≤ (8 * D * B / ρ) ^ 2 + A * B ^ 2 := by gcongr
    _ = _ := by rw [hAdef]; ring

/-- A smooth bump on the line, with bounds for its first two derivatives. -/
private theorem exists_bump : ∃ (b b' b'' : ℝ → ℝ) (c : ℝ), 0 ≤ c ∧ b 0 = 1 ∧
    (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≤ 1) ∧ (∀ x, 1 ≤ |x| → b x = 0) ∧ (∀ x, HasDerivAt b (b' x) x) ∧
    (∀ x, HasDerivAt b' (b'' x) x) ∧ (∀ x, |b' x| ≤ c) ∧ (∀ x, |b'' x| ≤ c) := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf').2
  obtain ⟨c₁, h₁⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous hf'.continuous
  obtain ⟨c₂, h₂⟩ := f.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hf''.continuous
  refine ⟨f, deriv f, deriv (deriv f), max c₁ c₂, ?_, ?_, fun x ↦ f.nonneg, fun x ↦ f.le_one,
    fun x hx ↦ ?_, fun x ↦ (hf.differentiable (by simp) x).hasDerivAt,
    fun x ↦ (hf'.differentiable (by simp) x).hasDerivAt,
    fun x ↦ (h₁ x).trans (le_max_left _ _), fun x ↦ (h₂ x).trans (le_max_right _ _)⟩
  · exact le_max_of_le_left ((norm_nonneg _).trans (h₁ 0))
  · exact f.one_of_mem_closedBall (by simp [f])
  · exact f.zero_of_le_dist (by simpa [f] using hx)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]

/-- `|∇_N h|² = |∇_M h|² + (∂h/∂t)²` at the point `(z, t)`, for `h = ext S F a`. -/
noncomputable def energy (S : BL.SpectralSystem M (riemannianVolume I M)) (F : Finset S.ι)
    (a : S.ι → ℝ) (t : ℝ) (z : M) : ℝ :=
  ‖mgradient I (ext S F a t) z‖ ^ 2 + ext S F (fun i ↦ S.lam i * a i) t z ^ 2

variable {S : BL.SpectralSystem M (riemannianVolume I M)}

omit [CompactSpace M] [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The gradient vanishes at a local maximum. -/
private theorem mgradient_eq_zero_of_isLocalMax' {f : M → ℝ} {x : M} (h : IsLocalMax f x) :
    mgradient I f x = 0 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  rw [mgradient_eq_zero_iff, mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
    (x := x) (mem_extChartAt_source x)]
  refine IsLocalMax.fderiv_eq_zero (IsLocalMax.comp_continuous ?_ (continuousAt_extChartAt_symm x))
  rwa [extChartAt_to_inv]

/-! ### Derivatives of the energy -/

variable (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ)
include h

omit [IsRiemannianManifold I M] in
private theorem mgradient_ext (t : ℝ) (z : M) :
    mgradient I (ext S F a t) z =
      ∑ i ∈ F, (a i * Real.exp (S.lam i * t)) • mgradient I (S.φ i) z :=
  BL.mgradient_sum_mul F (fun i ↦ a i * Real.exp (S.lam i * t))
    fun i ↦ ((h.contMDiff i).mdifferentiable (by simp)) z

omit [IsRiemannianManifold I M] in
private theorem hasDerivAt_mgradient_ext (t : ℝ) (z : M) :
    HasDerivAt (fun t ↦ mgradient I (ext S F a t) z)
      (mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z) t := by
  have e : (fun t ↦ mgradient I (ext S F a t) z) =
      fun t ↦ ∑ i ∈ F, (a i * Real.exp (S.lam i * t)) • mgradient I (S.φ i) z :=
    funext fun t ↦ mgradient_ext h F a t z
  rw [e, mgradient_ext h]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.smul_const ?_ _
  exact ((((hasDerivAt_id' t).const_mul (S.lam i)).exp).const_mul (a i)).congr_deriv (by ring)

omit [IsRiemannianManifold I M] in
private theorem hasDerivAt_energy (t : ℝ) (z : M) :
    HasDerivAt (fun t ↦ energy S F a t z)
      (2 * ⟪mgradient I (ext S F a t) z, mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z⟫_ℝ
        + 2 * ext S F (fun i ↦ S.lam i * a i) t z
          * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z) t := by
  refine ((hasDerivAt_mgradient_ext h F a t z).norm_sq.add
    ((hasDerivAt_ext S F (fun i ↦ S.lam i * a i) t z).pow 2)).congr_deriv ?_
  ring

omit [IsRiemannianManifold I M] in
private theorem hasDerivAt_deriv_energy (t : ℝ) (z : M) :
    HasDerivAt (fun t ↦
        2 * ⟪mgradient I (ext S F a t) z, mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z⟫_ℝ
        + 2 * ext S F (fun i ↦ S.lam i * a i) t z
          * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z)
      (2 * ‖mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z‖ ^ 2
        + 2 * ⟪mgradient I (ext S F a t) z,
          mgradient I (ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t) z⟫_ℝ
        + 2 * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z ^ 2
        + 2 * ext S F (fun i ↦ S.lam i * a i) t z
          * ext S F (fun i ↦ S.lam i * (S.lam i * (S.lam i * a i))) t z) t := by
  refine ((((hasDerivAt_mgradient_ext h F a t z).inner ℝ
    (hasDerivAt_mgradient_ext h F (fun i ↦ S.lam i * a i) t z)).const_mul 2).add
    (((hasDerivAt_ext S F (fun i ↦ S.lam i * a i) t z).const_mul 2).mul
      (hasDerivAt_ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z))).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  ring

omit [IsRiemannianManifold I M] in
private theorem contMDiff_norm_sq_mgradient_ext (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ ‖mgradient I (ext S F a t) z‖ ^ 2) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := inferInstanceAs (IsManifold I ∞ M)
  exact contMDiff_norm_sq_mgradient (n := ∞) (contMDiff_ext h F a t)

omit [IsRiemannianManifold I M] in
private theorem contMDiff_energy (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (energy S F a t) :=
  (contMDiff_norm_sq_mgradient_ext h F a t).add
    ((contMDiff_ext h F (fun i ↦ S.lam i * a i) t).pow 2)

omit [IsRiemannianManifold I M] in
private theorem continuous_energy : Continuous fun p : ℝ × M ↦ energy S F a p.1 p.2 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  refine Continuous.add ?_ ((continuous_ext S F _).pow 2)
  have e : (fun p : ℝ × M ↦ ‖mgradient I (ext S F a p.1) p.2‖ ^ 2) = fun p ↦
      ∑ i ∈ F, ∑ j ∈ F, a i * Real.exp (S.lam i * p.1) * (a j * Real.exp (S.lam j * p.1))
        * ⟪mgradient I (S.φ i) p.2, mgradient I (S.φ j) p.2⟫_ℝ := by
    funext p
    rw [← real_inner_self_eq_norm_sq, mgradient_ext h, BL.real_inner_sum_smul_sum_smul]
  rw [e]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hc := (continuous_inner_mgradient (I := I) ((h.contMDiff i).of_le h1)
    ((h.contMDiff j).of_le h1)).comp (continuous_snd (X := ℝ))
  exact Continuous.mul (by fun_prop) hc

omit [IsRiemannianManifold I M] in
/-- Bochner's inequality for the energy, `Δ_N |∇_N h|² ≥ -2K |∇_N h|²`. -/
private theorem energy_bochner {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x,
      2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ
        - 2 * K * ‖mgradient I f x‖ ^ 2 ≤
      laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x) (t : ℝ) (z : M) :
    -(2 * K * energy S F a t z) ≤ laplaceBeltrami I (energy S F a t) z
      + (2 * ‖mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z‖ ^ 2
        + 2 * ⟪mgradient I (ext S F a t) z,
          mgradient I (ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t) z⟫_ℝ
        + 2 * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z ^ 2
        + 2 * ext S F (fun i ↦ S.lam i * a i) t z
          * ext S F (fun i ↦ S.lam i * (S.lam i * (S.lam i * a i))) t z) := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have hu1 := contMDiff_ext h F (fun i ↦ S.lam i * a i) t
  have e : energy S F a t = (fun y ↦ ‖mgradient I (ext S F a t) y‖ ^ 2)
      + fun y ↦ ext S F (fun i ↦ S.lam i * a i) t y ^ 2 := rfl
  have eΔ : laplaceBeltrami I (ext S F a t) =
      -ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t :=
    funext fun y ↦ laplaceBeltrami_ext h F a t y
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ext S F (fun i ↦ S.lam i * a i) t y ^ 2) := hu1.pow 2
  have h1 := hB (ext S F a t) (contMDiff_ext h F a t) z
  rw [eΔ, mgradient_neg, inner_neg_right] at h1
  rw [e, laplaceBeltrami_add I ((contMDiff_norm_sq_mgradient_ext h F a t).of_le h2)
    (hsq.of_le h2), BL.laplaceBeltrami_sq hu1, laplaceBeltrami_ext h]
  have hK' : 0 ≤ K * ext S F (fun i ↦ S.lam i * a i) t z ^ 2 := by positivity
  have h3 := sq_nonneg ‖mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z‖
  have h4 := sq_nonneg (ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z)
  simp only [Pi.add_apply]
  linarith

omit h

set_option maxHeartbeats 800000 in
-- elaboration of the inner products on the tangent space is slow
omit [IsRiemannianManifold I M] in
/-- The computation at an interior maximum `(s, w)` of `(η θ)² |∇_N h|² + A h²`: the conditions in
space, and the conditions `ht1`, `ht2` in time for the values `θs`, `θ1`, `θ2` of `θ`, `θ'`, `θ''`,
bound the value at the maximum. -/
private theorem energy_at_max (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ) {K C₀ κ c A₀ : ℝ}
    (hK : 0 ≤ K)
    (hbochner : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x,
      2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ
        - 2 * K * ‖mgradient I f x‖ ^ 2 ≤
      laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x)
    (hC₀ : 0 < C₀) (hc : 0 ≤ c)
    (hA₀ : 2 * K + 8 * (C₀ + c) ^ 2 + (2 * C₀ + 2 * C₀ ^ 2 + 2 * c ^ 2 + 2 * c) < A₀)
    {z w : M} {s ρ B θs θ1 θ2 : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {η : M → ℝ}
    (hη : IsCutoffAt I C₀ κ z ρ η) (hθn : 0 ≤ θs) (hθ1 : θs ≤ 1) (hθ'le : |θ1| ≤ c / ρ)
    (hθ''le : |θ2| ≤ c / ρ ^ 2) (hk0 : η w * θs ≠ 0) (huB : |ext S F a s w| ≤ B)
    (hmaxM : IsLocalMax (fun y ↦ (η y * θs) ^ 2 * energy S F a s y
      + A₀ / ρ ^ 2 * ext S F a s y ^ 2) w)
    (ht1 : η w ^ 2 * (2 * θs * θ1 * energy S F a s w + θs ^ 2
        * (2 * ⟪mgradient I (ext S F a s) w,
            mgradient I (ext S F (fun i ↦ S.lam i * a i) s) w⟫_ℝ
          + 2 * ext S F (fun i ↦ S.lam i * a i) s w
            * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w))
      + A₀ / ρ ^ 2 * (2 * ext S F a s w * ext S F (fun i ↦ S.lam i * a i) s w) = 0)
    (ht2 : η w ^ 2 * ((2 * θ1 ^ 2 + 2 * θs * θ2) * energy S F a s w
        + 2 * (2 * θs * θ1)
          * (2 * ⟪mgradient I (ext S F a s) w,
              mgradient I (ext S F (fun i ↦ S.lam i * a i) s) w⟫_ℝ
            + 2 * ext S F (fun i ↦ S.lam i * a i) s w
              * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w)
        + θs ^ 2 * (2 * ‖mgradient I (ext S F (fun i ↦ S.lam i * a i) s) w‖ ^ 2
          + 2 * ⟪mgradient I (ext S F a s) w,
              mgradient I (ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s) w⟫_ℝ
          + 2 * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w ^ 2
          + 2 * ext S F (fun i ↦ S.lam i * a i) s w
            * ext S F (fun i ↦ S.lam i * (S.lam i * (S.lam i * a i))) s w))
      + A₀ / ρ ^ 2 * (2 * ext S F (fun i ↦ S.lam i * a i) s w ^ 2
          + 2 * ext S F a s w * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w) ≤ 0) :
    (η w * θs) ^ 2 * energy S F a s w + A₀ / ρ ^ 2 * ext S F a s w ^ 2
      ≤ (64 * (C₀ + c) ^ 2 + A₀) * (B / ρ) ^ 2 := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  set D := C₀ + c with hDdef
  set c₂ := 2 * C₀ + 2 * C₀ ^ 2 + 2 * c ^ 2 + 2 * c with hc₂def
  have hD : 0 ≤ D := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have : 0 < A₀ := lt_of_le_of_lt (by positivity) hA₀
  set A := A₀ / ρ ^ 2 with hAdef
  have : 0 < A := by positivity
  set u1 := fun i ↦ S.lam i * a i with hu1def
  set u2 := fun i ↦ S.lam i * u1 i with hu2def
  set u3 := fun i ↦ S.lam i * u2 i with hu3def
  set P1 : ℝ := 2 * ⟪mgradient I (ext S F a s) w, mgradient I (ext S F u1 s) w⟫_ℝ
    + 2 * ext S F u1 s w * ext S F u2 s w with hP1def
  set P2 : ℝ := 2 * ‖mgradient I (ext S F u1 s) w‖ ^ 2
    + 2 * ⟪mgradient I (ext S F a s) w, mgradient I (ext S F u2 s) w⟫_ℝ
    + 2 * ext S F u2 s w ^ 2 + 2 * ext S F u1 s w * ext S F u3 s w with hP2def
  -- the derivatives in space at the maximum
  set e2 : M → ℝ := fun y ↦ η y ^ 2 with he2def
  set v2 : M → ℝ := fun y ↦ ext S F a s y ^ 2 with hv2def
  set P : M → ℝ := energy S F a s with hPdef
  have hu : ContMDiff I 𝓘(ℝ) ∞ (ext S F a s) := contMDiff_ext h F a s
  have hPs : ContMDiff I 𝓘(ℝ) ∞ P := contMDiff_energy h F a s
  have he2 : ContMDiff I 𝓘(ℝ) ∞ e2 := hη.contMDiff.pow 2
  have hv2 : ContMDiff I 𝓘(ℝ) ∞ v2 := hu.pow 2
  have heP : ContMDiff I 𝓘(ℝ) 2 (e2 * P) := (he2.mul hPs).of_le h2
  have hf1 : ContMDiff I 𝓘(ℝ) 2 (θs ^ 2 • (e2 * P)) :=
    heP.const_smul (θs ^ 2)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 (A • v2) := (hv2.of_le h2).const_smul A
  have eQ : (fun y ↦ (η y * θs) ^ 2 * energy S F a s y + A * ext S F a s y ^ 2)
      = θs ^ 2 • (e2 * P) + A • v2 := by
    funext y
    simp only [he2def, hv2def, hPdef, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    ring
  rw [eQ] at hmaxM
  have hx2 := laplaceBeltrami_nonpos_of_isLocalMax (I := I) (hf1.add hf2).contMDiffAt
    BoundarylessManifold.isInteriorPoint hmaxM
  rw [laplaceBeltrami_add I hf1 hf2, laplaceBeltrami_smul I _ heP,
    laplaceBeltrami_smul I _ (hv2.of_le h2), laplaceBeltrami_mul I (he2.of_le h2) (hPs.of_le h2),
    hv2def, BL.laplaceBeltrami_sq hu, laplaceBeltrami_ext h] at hx2
  have hmd {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) : MDifferentiableAt I 𝓘(ℝ) f w :=
    (hf w).mdifferentiableAt two_ne_zero
  have hgv : mgradient I v2 w = (2 * ext S F a s w) • mgradient I (ext S F a s) w := by
    have e : v2 = ext S F a s * ext S F a s := funext fun y ↦ sq _
    rw [e, mgradient_mul_apply (hmd (hu.of_le h2)) (hmd (hu.of_le h2)), two_mul, add_smul]
  have hx1 := mgradient_eq_zero_of_isLocalMax' (I := I) hmaxM
  rw [mgradient_add_apply (hmd hf1) (hmd hf2), mgradient_smul, mgradient_smul, Pi.smul_apply,
    Pi.smul_apply, mgradient_mul_apply (hmd (he2.of_le h2)) (hmd (hPs.of_le h2)), hgv] at hx1
  have he2val : e2 w = η w ^ 2 := rfl
  set Y := mgradient I e2 w with hYdef
  set X := mgradient I P w
  set U := mgradient I (ext S F a s) w
  -- bounds for the cut-off
  have hηn : 0 ≤ η w := hη.nonneg w
  have hη1 : η w ≤ 1 := hη.le_one w
  set k := η w * θs with hkdef
  have hk : 0 < k := lt_of_le_of_ne (mul_nonneg hηn hθn) (Ne.symm hk0)
  have hk1 : k ≤ 1 := (mul_le_of_le_one_right hηn hθ1).trans hη1
  have hgη : ‖mgradient I η w‖ ≤ C₀ / ρ := hη.norm_mgradient_le w
  have hYeq : Y = (2 * η w) • mgradient I η w := by
    have e : e2 = η * η := funext fun y ↦ sq _
    have hηd := hmd (hη.contMDiff.of_le h2)
    rw [hYdef, e, mgradient_mul_apply hηd hηd, two_mul, add_smul]
  have hζx : ‖θs ^ 2 • Y‖ ≤ 2 * k * (C₀ / ρ) := by
    rw [hYeq, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    calc θs ^ 2 * (2 * η w * ‖mgradient I η w‖) ≤ θs ^ 2 * (2 * η w * (C₀ / ρ)) := by gcongr
      _ = 2 * k * (C₀ / ρ) * θs := by rw [hkdef]; ring
      _ ≤ 2 * k * (C₀ / ρ) := mul_le_of_le_one_right (by positivity) hθ1
  have hζs : |η w ^ 2 * (2 * θs * θ1)| ≤ 2 * k * (c / ρ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * θs)]
    calc η w ^ 2 * (2 * θs * |θ1|) ≤ η w ^ 2 * (2 * θs * (c / ρ)) := by gcongr
      _ = 2 * k * (c / ρ) * η w := by rw [hkdef]; ring
      _ ≤ 2 * k * (c / ρ) := mul_le_of_le_one_right (by positivity) hη1
  have hGle : ‖θs ^ 2 • Y‖ ^ 2 + (η w ^ 2 * (2 * θs * θ1)) ^ 2
      ≤ 4 * D ^ 2 * k ^ 2 / ρ ^ 2 := by
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hζx 2
    have h5 := pow_le_pow_left₀ (abs_nonneg _) hζs 2
    rw [sq_abs] at h5
    refine (add_le_add h4 h5).trans ?_
    have h6 : C₀ ^ 2 + c ^ 2 ≤ D ^ 2 := by
      rw [hDdef]; nlinarith [mul_nonneg hC₀.le hc]
    calc (2 * k * (C₀ / ρ)) ^ 2 + (2 * k * (c / ρ)) ^ 2
        = 4 * (C₀ ^ 2 + c ^ 2) * k ^ 2 / ρ ^ 2 := by ring
      _ ≤ 4 * D ^ 2 * k ^ 2 / ρ ^ 2 := by gcongr
  have hE : |laplaceBeltrami I e2 w| ≤ (2 * C₀ + 2 * C₀ ^ 2) / ρ ^ 2 := by
    rw [he2def, BL.laplaceBeltrami_sq hη.contMDiff]
    have h1 := hη.abs_laplaceBeltrami_le w
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * η w),
      abs_of_nonneg (by positivity : 0 ≤ 2 * ‖mgradient I η w‖ ^ 2)]
    calc 2 * η w * |laplaceBeltrami I η w| + 2 * ‖mgradient I η w‖ ^ 2
        ≤ 2 * 1 * (C₀ / ρ ^ 2) + 2 * (C₀ / ρ) ^ 2 := by gcongr
      _ = _ := by ring
  have hτ'' : |2 * θ1 ^ 2 + 2 * θs * θ2| ≤ (2 * c ^ 2 + 2 * c) / ρ ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * θ1 ^ 2), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * θs), ← sq_abs (θ1)]
    calc 2 * |θ1| ^ 2 + 2 * θs * |θ2| ≤ 2 * (c / ρ) ^ 2 + 2 * 1 * (c / ρ ^ 2) := by gcongr
      _ = _ := by ring
  have hL : |θs ^ 2 * laplaceBeltrami I e2 w + η w ^ 2 * (2 * θ1 ^ 2 + 2 * θs * θ2)|
      ≤ c₂ / ρ ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (θs)), abs_of_nonneg (sq_nonneg (η w))]
    calc _ ≤ 1 * ((2 * C₀ + 2 * C₀ ^ 2) / ρ ^ 2) + 1 * ((2 * c ^ 2 + 2 * c) / ρ ^ 2) := by
          gcongr
          · exact pow_le_one₀ hθn hθ1
          · exact pow_le_one₀ hηn hη1
      _ = c₂ / ρ ^ 2 := by rw [hc₂def]; ring
  -- the pairing with `∇_N h`
  set r := Real.sqrt (P w) with hrdef
  have hPnn : 0 ≤ P w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr2 : r ^ 2 = P w := Real.sq_sqrt hPnn
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  clear_value r
  have hPw : P w = ‖U‖ ^ 2 + ext S F u1 s w ^ 2 := rfl
  have hZ : |⟪θs ^ 2 • Y, U⟫_ℝ + η w ^ 2 * (2 * θs * θ1) * ext S F u1 s w|
      ≤ 2 * D * k * r / ρ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : |⟪θs ^ 2 • Y, U⟫_ℝ + η w ^ 2 * (2 * θs * θ1) * ext S F u1 s w|
        ≤ ‖θs ^ 2 • Y‖ * ‖U‖ + |η w ^ 2 * (2 * θs * θ1)| * |ext S F u1 s w| := by
      refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
      rw [abs_mul]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3
    refine h3.trans ?_
    have h4 : ∀ x y p q : ℝ, (x * p + y * q) ^ 2 ≤ (x ^ 2 + y ^ 2) * (p ^ 2 + q ^ 2) :=
      fun x y p q ↦ by nlinarith [sq_nonneg (x * q - y * p)]
    refine (h4 _ _ _ _).trans ?_
    rw [sq_abs, sq_abs, ← hPw, ← hr2]
    calc (‖θs ^ 2 • Y‖ ^ 2 + (η w ^ 2 * (2 * θs * θ1)) ^ 2) * r ^ 2
        ≤ (4 * D ^ 2 * k ^ 2 / ρ ^ 2) * r ^ 2 := by gcongr
      _ = (2 * D * k * r / ρ) ^ 2 := by ring
  -- the equations at the maximum
  have hX : η w ^ 2 * θs ^ 2 * ⟪θs ^ 2 • Y, X⟫_ℝ =
      -(r ^ 2 * ‖θs ^ 2 • Y‖ ^ 2) - 2 * A * ext S F a s w * ⟪θs ^ 2 • Y, U⟫_ℝ := by
    have h1 := congrArg (fun V ↦ ⟪θs ^ 2 • Y, V⟫_ℝ) hx1
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, he2val] at h1
    rw [← real_inner_self_eq_norm_sq, hr2]
    simp only [real_inner_smul_left, real_inner_smul_right] at h1 ⊢
    linear_combination h1
  have hT : k ^ 2 * P1 * (η w ^ 2 * (2 * θs * θ1)) =
      -(r ^ 2 * (η w ^ 2 * (2 * θs * θ1)) ^ 2)
      - 2 * A * ext S F a s w * ext S F u1 s w * (η w ^ 2 * (2 * θs * θ1)) := by
    simp only [← hr2] at ht1
    rw [hkdef]
    linear_combination (η w ^ 2 * (2 * θs * θ1)) * ht1
  have hboch := energy_bochner h F a hK hbochner s w
  rw [← hu1def, ← hu2def, ← hu3def, ← hP2def, ← hPdef, ← hr2] at hboch
  have hsum : k ^ 4 * (laplaceBeltrami I P w + P2)
      - 2 * r ^ 2 * (‖θs ^ 2 • Y‖ ^ 2 + (η w ^ 2 * (2 * θs * θ1)) ^ 2)
      - 4 * (A₀ / ρ ^ 2) * ext S F a s w
        * (⟪θs ^ 2 • Y, U⟫_ℝ + η w ^ 2 * (2 * θs * θ1) * ext S F u1 s w)
      + k ^ 2 * r ^ 2 * (θs ^ 2 * laplaceBeltrami I e2 w
        + η w ^ 2 * (2 * θ1 ^ 2 + 2 * θs * θ2))
      + 2 * (A₀ / ρ ^ 2) * k ^ 2 * r ^ 2 ≤ 0 := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (add_nonpos hx2 ht2)
    refine le_trans (le_of_eq ?_) h1
    rw [← hr2, he2val]
    have hr3 : r ^ 2 = ‖U‖ ^ 2 + ext S F u1 s w ^ 2 := hr2.trans hPw
    rw [← hAdef]
    simp only [real_inner_smul_left] at hX ⊢
    rw [hkdef] at hT ⊢
    linear_combination (-2 : ℝ) * hX - 2 * hT + 2 * A * (η w * θs) ^ 2 * hr3
  rw [← hr2]
  exact bernstein_ineq (u := ext S F a s w) hρ hρ1 hk hk1 hr0 huB hK hD hc₂ hA₀ hboch hGle hL hZ
    hsum

/-- **The gradient estimate (3.3)** for the harmonic extension, on the cylinder of centre `(z, t)`
and radius `ρ`: `|∇_N h(z, t)| ≤ C ((1 + ρ) / ρ) sup |h|`. The constant depends only on `M`. -/
theorem exists_energy_le (h : S.IsLaplace I) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ B : ℝ), 0 < ρ →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      energy S F a t z ≤ (C * ((1 + ρ) / ρ) * B) ^ 2 := by
  obtain ⟨K, hK, hbochner⟩ := BL.exists_bochner I M
  obtain ⟨C₀, κ, hC₀, hκ, -, hcut⟩ := exists_isCutoffAt I M
  obtain ⟨b, b', b'', c, hc, hb0, hbn, hb1, hbz, hbd, hbd', hb', hb''⟩ := exists_bump
  set D := C₀ + c
  set c₂ := 2 * C₀ + 2 * C₀ ^ 2 + 2 * c ^ 2 + 2 * c
  set A₀ := 2 * K + 8 * D ^ 2 + c₂ + 1 with hA₀def
  have : 0 ≤ D := by positivity
  have : 0 ≤ c₂ := by positivity
  have : 0 < A₀ := by positivity
  set C := Real.sqrt (64 * D ^ 2 + A₀)
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC2 : C ^ 2 = 64 * D ^ 2 + A₀ := Real.sq_sqrt (by positivity)
  refine ⟨C, hC, fun F a z t ρ B hρ hbd_u ↦ ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbd_u z t (by simpa using hρ.le) (by simpa using hρ.le))
  suffices key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      energy S F a t z ≤ (C * (B / ρ)) ^ 2 by
    rcases le_total ρ 1 with hρ1 | hρ1
    · refine (key ρ hρ hρ1 hbd_u).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have : B / ρ ≤ (1 + ρ) / ρ * B := by
        rw [div_mul_eq_mul_div]
        gcongr
        exact le_mul_of_one_le_left hB (by linarith)
      rw [mul_assoc]
      gcongr
    · have h1 := key 1 one_pos le_rfl fun w s hw hs ↦ hbd_u w s (hw.trans hρ1) (hs.trans hρ1)
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      rw [div_one, mul_assoc]
      gcongr
      exact le_mul_of_one_le_left hB (by rw [one_le_div hρ]; linarith)
  clear hbd_u hρ ρ
  intro ρ hρ hρ1 hbd_u
  obtain ⟨η, hη⟩ := hcut z ρ hρ hρ1
  set θ : ℝ → ℝ := fun s ↦ b ((s - t) / ρ) with hθdef
  set A := A₀ / ρ ^ 2 with hAdef
  have : 0 < A := by positivity
  set Q : ℝ × M → ℝ := fun p ↦
    (η p.2 * θ p.1) ^ 2 * energy S F a p.1 p.2 + A * ext S F a p.1 p.2 ^ 2 with hQdef
  have hbcont : Continuous b := continuous_iff_continuousAt.2 fun x ↦ (hbd x).continuousAt
  have hQcont : Continuous Q := by
    have h1 : Continuous fun p : ℝ × M ↦ η p.2 := hη.contMDiff.continuous.comp continuous_snd
    have h3 : Continuous fun p : ℝ × M ↦ θ p.1 := by rw [hθdef]; fun_prop
    exact (((h1.mul h3).pow 2).mul (continuous_energy h F a)).add
      (((continuous_ext S F a).pow 2).const_mul A)
  set Z : Set (ℝ × M) := Set.Icc (t - ρ) (t + ρ) ×ˢ Metric.closedBall z ρ
  have hZc : IsCompact Z := isCompact_Icc.prod Metric.isClosed_closedBall.isCompact
  have htz : (t, z) ∈ Z :=
    ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self hρ.le⟩
  obtain ⟨⟨s, w⟩, hq, hmax⟩ := hZc.exists_isMaxOn ⟨_, htz⟩ hQcont.continuousOn
  have hsZ : |s - t| ≤ ρ := by
    obtain ⟨h1, h3⟩ := hq.1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have huB : |ext S F a s w| ≤ B :=
    hbd_u w s (by rw [dist_comm]; exact Metric.mem_closedBall.1 hq.2) hsZ
  -- the value at the maximum bounds the energy at the centre
  have hcentre : energy S F a t z ≤ Q (s, w) := by
    have h1 : η z = 1 := hη.eq_one z (by rw [dist_self]; positivity)
    have h3 : θ t = 1 := by simp [hθdef, hb0]
    refine le_trans ?_ (hmax htz)
    simp only [hQdef, h1, h3, mul_one, one_pow, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  refine hcentre.trans ?_
  have hgoal : (C * (B / ρ)) ^ 2 = (64 * D ^ 2 + A₀) * (B / ρ) ^ 2 := by rw [mul_pow, hC2]
  rw [hgoal]
  by_cases hk0 : η w * θ s = 0
  · have h1 : ext S F a s w ^ 2 ≤ B ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le huB) (le_of_abs_le huB)
    calc Q (s, w) = A * ext S F a s w ^ 2 := by simp [hQdef, hk0]
      _ ≤ A * B ^ 2 := by gcongr
      _ = A₀ * (B / ρ) ^ 2 := by rw [hAdef]; ring
      _ ≤ (64 * D ^ 2 + A₀) * (B / ρ) ^ 2 := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  have hηw : η w ≠ 0 := left_ne_zero_of_mul hk0
  have hθs : θ s ≠ 0 := right_ne_zero_of_mul hk0
  have hwball : dist w z < ρ := by
    rw [dist_comm]
    exact lt_of_not_ge fun hge ↦ hηw (hη.eq_zero w hge)
  have hsball : |s - t| < ρ := by
    refine lt_of_not_ge fun hge ↦ hθs (hbz _ ?_)
    rw [abs_div, abs_of_pos hρ, one_le_div hρ]
    exact hge
  -- the two maxima
  have hmaxM : IsLocalMax (fun y ↦ Q (s, y)) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hwball)] with y hy
    refine hmax (show (s, y) ∈ Z from ⟨hq.1, ?_⟩)
    exact Metric.ball_subset_closedBall hy
  have hmaxR : IsLocalMax (fun r ↦ Q (r, w)) s := by
    have : Set.Ioo (t - ρ) (t + ρ) ∈ 𝓝 s := by
      obtain ⟨h1, h3⟩ := abs_lt.1 hsball
      exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with r hr
    exact hmax (show (r, w) ∈ Z from ⟨Set.Ioo_subset_Icc_self hr, hq.2⟩)
  -- derivatives of the cut-off in time
  set θ' : ℝ → ℝ := fun s ↦ b' ((s - t) / ρ) / ρ with hθ'def
  set θ'' : ℝ → ℝ := fun s ↦ b'' ((s - t) / ρ) / ρ ^ 2 with hθ''def
  have hin (r : ℝ) : HasDerivAt (fun r ↦ (r - t) / ρ) (1 / ρ) r :=
    ((hasDerivAt_id' r).sub_const t).div_const ρ
  have hθd (r : ℝ) : HasDerivAt θ (θ' r) r :=
    ((hbd _).comp r (hin r)).congr_deriv (by rw [hθ'def]; ring)
  have hθd' (r : ℝ) : HasDerivAt θ' (θ'' r) r :=
    (((hbd' _).comp r (hin r)).div_const ρ).congr_deriv (by rw [hθ''def]; ring)
  have hθ'le : |θ' s| ≤ c / ρ := by
    rw [hθ'def]
    simp only [abs_div, abs_of_pos hρ]
    gcongr
    exact hb' _
  have hθ''le : |θ'' s| ≤ c / ρ ^ 2 := by
    rw [hθ''def]
    simp only [abs_div, abs_pow, abs_of_pos hρ]
    gcongr
    exact hb'' _
  -- first and second derivative in time at the maximum
  set u1 := fun i ↦ S.lam i * a i with hu1def
  set u2 := fun i ↦ S.lam i * u1 i with hu2def
  set u3 := fun i ↦ S.lam i * u2 i with hu3def
  set P1 : ℝ → ℝ := fun r ↦
    2 * ⟪mgradient I (ext S F a r) w, mgradient I (ext S F u1 r) w⟫_ℝ
      + 2 * ext S F u1 r w * ext S F u2 r w with hP1def
  set P2 : ℝ := 2 * ‖mgradient I (ext S F u1 s) w‖ ^ 2
    + 2 * ⟪mgradient I (ext S F a s) w, mgradient I (ext S F u2 s) w⟫_ℝ
    + 2 * ext S F u2 s w ^ 2 + 2 * ext S F u1 s w * ext S F u3 s w with hP2def
  set G1 : ℝ → ℝ := fun r ↦
    η w ^ 2 * (2 * θ r * θ' r * energy S F a r w + θ r ^ 2 * P1 r)
      + A * (2 * ext S F a r w * ext S F u1 r w) with hG1def
  have hG (r : ℝ) : HasDerivAt (fun r ↦ Q (r, w)) (G1 r) r := by
    have e : (fun r ↦ Q (r, w)) = fun r ↦
        η w ^ 2 * (θ r ^ 2 * energy S F a r w) + A * ext S F a r w ^ 2 := by
      funext r
      simp only [hQdef]
      ring
    rw [e]
    refine (((((hθd r).pow 2).mul (hasDerivAt_energy h F a r w)).const_mul (η w ^ 2)).add
      (((hasDerivAt_ext S F a r w).pow 2).const_mul A)).congr_deriv ?_
    simp only [hG1def, hP1def, hu1def, hu2def, Pi.pow_apply]
    ring
  have hG' : HasDerivAt G1
      (η w ^ 2 * ((2 * θ' s ^ 2 + 2 * θ s * θ'' s) * energy S F a s w
        + 2 * (2 * θ s * θ' s) * P1 s + θ s ^ 2 * P2)
        + A * (2 * ext S F u1 s w ^ 2 + 2 * ext S F a s w * ext S F u2 s w)) s := by
    refine (((((((hθd s).const_mul 2).mul (hθd' s)).mul (hasDerivAt_energy h F a s w)).add
      (((hθd s).pow 2).mul (hasDerivAt_deriv_energy h F a s w))).const_mul (η w ^ 2)).add
      ((((hasDerivAt_ext S F a s w).const_mul 2).mul
        (hasDerivAt_ext S F u1 s w)).const_mul A)).congr_deriv ?_
    simp only [hP1def, hP2def, hu1def, hu2def, hu3def, Pi.pow_apply, Pi.mul_apply]
    ring
  have ht1 : G1 s = 0 := hmaxR.hasDerivAt_eq_zero (hG s)
  have ht2 := deriv_deriv_nonpos_of_isLocalMax hmaxR (hG s).continuousAt
  have hderiv : deriv (fun r ↦ Q (r, w)) = G1 := funext fun r ↦ (hG r).deriv
  rw [hderiv, hG'.deriv] at ht2
  exact energy_at_max h F a hK hbochner hC₀ hc (by rw [hA₀def]; exact lt_add_one _) hρ hρ1 hη
    (hbn _) (hb1 _) hθ'le hθ''le hk0 huB hmaxM ht1 ht2

/-- The corresponding Lipschitz estimate near the centre of a cylinder of radius `ρ ≤ 1`. -/
theorem exists_abs_ext_sub_le (h : S.IsLaplace I) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ < 1 ∧
    ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ B : ℝ), 0 < ρ → ρ ≤ 1 →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      ∀ w s, dist z w ≤ κ * ρ → |s - t| ≤ κ * ρ →
        |ext S F a s w - ext S F a t z| ≤ C / ρ * (dist z w + |s - t|) * B := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  obtain ⟨C₁, hC₁, henergy⟩ := exists_energy_le h
  obtain ⟨C₀, κ, hC₀, hκ, hκ1, hcut⟩ := exists_isCutoffAt I M
  refine ⟨3 * C₁ + 2 * C₀, κ / 2, by positivity, by positivity, by linarith,
    fun F a z t ρ B hρ hρ1 hbd w s hw hs ↦ ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbd z t (by simpa using hρ.le) (by simpa using hρ.le))
  set L := 3 * C₁ * B / ρ with hLdef
  have hL : 0 ≤ L := by positivity
  have hκρ : κ / 2 * ρ ≤ ρ / 2 := by
    have := mul_le_mul_of_nonneg_right hκ1.le hρ.le
    linarith
  have hder : ∀ w' s', dist z w' ≤ ρ / 2 → |s' - t| ≤ ρ / 2 →
      ‖mgradient I (ext S F a s') w'‖ ≤ L ∧ |ext S F (fun i ↦ S.lam i * a i) s' w'| ≤ L := by
    intro w' s' hw' hs'
    have h1 := henergy F a w' s' (ρ / 2) B (by positivity) fun x r hx hr ↦ hbd x r
      (by linarith [dist_triangle z w' x]) (by linarith [abs_sub_le r s' t])
    have h3 : C₁ * ((1 + ρ / 2) / (ρ / 2)) * B ≤ L := by
      have : (1 + ρ / 2) / (ρ / 2) ≤ 3 / ρ := by
        rw [div_le_div_iff₀ (by positivity) hρ]
        nlinarith
      calc C₁ * ((1 + ρ / 2) / (ρ / 2)) * B ≤ C₁ * (3 / ρ) * B := by gcongr
        _ = L := by rw [hLdef]; ring
    have h4 : energy S F a s' w' ≤ L ^ 2 :=
      h1.trans (pow_le_pow_left₀ (by positivity) h3 2)
    unfold energy at h4
    constructor
    · refine le_of_sq_le_sq ?_ hL
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans h4
    · refine abs_le_of_sq_le_sq ?_ hL
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans h4
  have hst : |s - t| ≤ ρ / 2 := hs.trans hκρ
  have hzz : dist z z ≤ ρ / 2 := by rw [dist_self]; positivity
  -- in time
  have htime : |ext S F a s z - ext S F a t z| ≤ L * |s - t| := by
    have := (convex_closedBall t (ρ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ ext S F a r z) (f' := fun r ↦ ext S F (fun i ↦ S.lam i * a i) r z) (C := L)
      (x := t) (y := s) (fun r _ ↦ (hasDerivAt_ext S F a r z).hasDerivWithinAt)
      (fun r hr ↦ (hder z r hzz (by simpa [Real.dist_eq] using hr)).2)
      (Metric.mem_closedBall_self (by positivity)) (by simpa [Real.dist_eq] using hst)
    simpa only [Real.norm_eq_abs] using this
  -- in space
  have hspace : |ext S F a s w - ext S F a s z| ≤ (2 * C₀ + 3 * C₁) * B / ρ * dist z w := by
    obtain ⟨η, hη⟩ := hcut z (ρ / 2) (by positivity) (by linarith)
    set v : M → ℝ := η * ext S F a s with hvdef
    have hu := contMDiff_ext h F a s
    have hv : ContMDiff I 𝓘(ℝ) ∞ v := hη.contMDiff.mul hu
    have hgrad : ∀ x, ‖mgradient I v x‖ ≤ (2 * C₀ + 3 * C₁) * B / ρ := by
      intro x
      rcases le_or_gt (dist z x) (ρ / 2) with hx | hx
      · have hηd : MDifferentiableAt I 𝓘(ℝ) η x :=
          (hη.contMDiff.of_le h2 x).mdifferentiableAt two_ne_zero
        have hud : MDifferentiableAt I 𝓘(ℝ) (ext S F a s) x :=
          (hu.of_le h2 x).mdifferentiableAt two_ne_zero
        rw [hvdef, mgradient_mul_apply hηd hud]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hη.nonneg x), Real.norm_eq_abs]
        have h1 := (hder x s hx hst).1
        have h3 := hbd x s (hx.trans (by linarith)) (hst.trans (by linarith))
        calc η x * ‖mgradient I (ext S F a s) x‖ + |ext S F a s x| * ‖mgradient I η x‖
            ≤ 1 * L + B * (C₀ / (ρ / 2)) := by
              gcongr
              exacts [hη.le_one x, hη.norm_mgradient_le x]
          _ = _ := by rw [hLdef]; ring
      · have hsupp : tsupport v ⊆ Metric.closedBall z (ρ / 2) := by
          refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
          rw [Metric.mem_closedBall, dist_comm]
          exact le_of_not_ge fun hge ↦ hy (by simp [hvdef, hη.eq_zero y hge])
        have hx' : x ∉ tsupport v := fun hmem ↦ by
          have := Metric.mem_closedBall.1 (hsupp hmem)
          rw [dist_comm] at this
          exact hx.not_ge this
        rw [mgradient_eq_zero_of_notMem_tsupport hx', norm_zero]
        positivity
    have h1 : η w = 1 := hη.eq_one w (hw.trans_eq (by ring))
    have h3 : η z = 1 := hη.eq_one z (by rw [dist_self]; positivity)
    have := BL.abs_sub_le_of_norm_mgradient_le hv hgrad w z
    simpa only [hvdef, Pi.mul_apply, h1, h3, one_mul, dist_comm w z] using this
  calc |ext S F a s w - ext S F a t z|
      ≤ |ext S F a s w - ext S F a s z| + |ext S F a s z - ext S F a t z| := abs_sub_le _ _ _
    _ ≤ (2 * C₀ + 3 * C₁) * B / ρ * dist z w + L * |s - t| := add_le_add hspace htime
    _ ≤ (3 * C₁ + 2 * C₀) * B / ρ * dist z w + (3 * C₁ + 2 * C₀) * B / ρ * |s - t| := by
        rw [hLdef]
        gcongr ?_ * _ / _ * _ + ?_ * _ / _ * _
        · linarith
        · linarith
    _ = (3 * C₁ + 2 * C₀) / ρ * (dist z w + |s - t|) * B := by ring

end CLS
