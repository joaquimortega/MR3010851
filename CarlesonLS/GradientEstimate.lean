/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.Cutoff
public import CarlesonLS.Extension
public import CarlesonLS.BL.Manifold.Chart
public import TauCeti.Analysis.Calculus.DerivativeTest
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

/-! ### Inequalities at a maximum -/

/-- The bounds for the derivatives of the square of the cut-off `(η θ)²`: `e`, `G`, `l` are the
values of `η`, `∇η`, `Δη`, and `θs`, `θ1`, `θ2` those of `θ`, `θ'`, `θ''`. -/
private theorem cutoff_bounds {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {C₀ c ρ e θs θ1 θ2 l : ℝ} {G : W} (hC₀ : 0 < C₀) (hc : 0 ≤ c) (hρ : 0 < ρ) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hθn : 0 ≤ θs) (hθ1 : θs ≤ 1) (hθ'le : |θ1| ≤ c / ρ) (hθ''le : |θ2| ≤ c / ρ ^ 2)
    (hG : ‖G‖ ≤ C₀ / ρ) (hl : |l| ≤ C₀ / ρ ^ 2) :
    ‖θs ^ 2 • (2 * e) • G‖ ^ 2 + (e ^ 2 * (2 * θs * θ1)) ^ 2
        ≤ 4 * (C₀ + c) ^ 2 * (e * θs) ^ 2 / ρ ^ 2 ∧
      |θs ^ 2 * (2 * e * l + 2 * ‖G‖ ^ 2) + e ^ 2 * (2 * θ1 ^ 2 + 2 * θs * θ2)|
        ≤ (2 * C₀ + 2 * C₀ ^ 2 + 2 * c ^ 2 + 2 * c) / ρ ^ 2 := by
  constructor
  · have hx : ‖θs ^ 2 • (2 * e) • G‖ ≤ 2 * (e * θs) * (C₀ / ρ) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      calc θs ^ 2 * (2 * e * ‖G‖) ≤ θs ^ 2 * (2 * e * (C₀ / ρ)) := by gcongr
        _ = 2 * (e * θs) * (C₀ / ρ) * θs := by ring
        _ ≤ 2 * (e * θs) * (C₀ / ρ) := mul_le_of_le_one_right (by positivity) hθ1
    have hs : |e ^ 2 * (2 * θs * θ1)| ≤ 2 * (e * θs) * (c / ρ) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * θs)]
      calc e ^ 2 * (2 * θs * |θ1|) ≤ e ^ 2 * (2 * θs * (c / ρ)) := by gcongr
        _ = 2 * (e * θs) * (c / ρ) * e := by ring
        _ ≤ 2 * (e * θs) * (c / ρ) := mul_le_of_le_one_right (by positivity) he1
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have h5 := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at h5
    refine (add_le_add h4 h5).trans ?_
    have h6 : C₀ ^ 2 + c ^ 2 ≤ (C₀ + c) ^ 2 := by nlinarith [mul_nonneg hC₀.le hc]
    calc (2 * (e * θs) * (C₀ / ρ)) ^ 2 + (2 * (e * θs) * (c / ρ)) ^ 2
        = 4 * (C₀ ^ 2 + c ^ 2) * (e * θs) ^ 2 / ρ ^ 2 := by ring
      _ ≤ 4 * (C₀ + c) ^ 2 * (e * θs) ^ 2 / ρ ^ 2 := by gcongr
  · have hE : |2 * e * l + 2 * ‖G‖ ^ 2| ≤ (2 * C₀ + 2 * C₀ ^ 2) / ρ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * e),
        abs_of_nonneg (by positivity : 0 ≤ 2 * ‖G‖ ^ 2)]
      calc 2 * e * |l| + 2 * ‖G‖ ^ 2 ≤ 2 * 1 * (C₀ / ρ ^ 2) + 2 * (C₀ / ρ) ^ 2 := by gcongr
        _ = _ := by ring
    have hτ : |2 * θ1 ^ 2 + 2 * θs * θ2| ≤ (2 * c ^ 2 + 2 * c) / ρ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * θ1 ^ 2), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * θs), ← sq_abs θ1]
      calc 2 * |θ1| ^ 2 + 2 * θs * |θ2| ≤ 2 * (c / ρ) ^ 2 + 2 * 1 * (c / ρ ^ 2) := by gcongr
        _ = _ := by ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg θs), abs_of_nonneg (sq_nonneg e)]
    calc _ ≤ 1 * ((2 * C₀ + 2 * C₀ ^ 2) / ρ ^ 2) + 1 * ((2 * c ^ 2 + 2 * c) / ρ ^ 2) := by
          gcongr
          · exact pow_le_one₀ hθn hθ1
          · exact pow_le_one₀ he0 he1
      _ = _ := by ring

/-- The Cauchy–Schwarz inequality in `W × ℝ`. -/
private theorem abs_inner_add_mul_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Y U : W) (y v : ℝ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hY : ‖Y‖ ^ 2 + y ^ 2 ≤ a ^ 2)
    (hU : r ^ 2 = ‖U‖ ^ 2 + v ^ 2) : |⟪Y, U⟫_ℝ + y * v| ≤ a * r := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h1 : |⟪Y, U⟫_ℝ + y * v| ≤ ‖Y‖ * ‖U‖ + |y| * |v| := by
    refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
    rw [abs_mul]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h3
  refine h3.trans ?_
  have h4 : (‖Y‖ * ‖U‖ + |y| * |v|) ^ 2 ≤ (‖Y‖ ^ 2 + |y| ^ 2) * (‖U‖ ^ 2 + |v| ^ 2) := by
    nlinarith [sq_nonneg (‖Y‖ * |v| - |y| * ‖U‖)]
  refine h4.trans ?_
  rw [sq_abs, sq_abs, ← hU, mul_pow]
  gcongr

/-- The conditions at the maximum, combined: `X`, `Y`, `U` are the gradients of `|∇_N h|²`, `η²` and
`h`, and `r²`, `P1`, `P2`, `LP` are the values of `|∇_N h|²`, of its two derivatives in time and of
its Laplacian. -/
private theorem combine_at_max {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {X Y U : W} {e θs θ1 T A u u1 u2 P1 P2 LP LE r : ℝ}
    (hx1 : θs ^ 2 • (e ^ 2 • X + r ^ 2 • Y) + A • (2 * u) • U = 0)
    (hx2 : θs ^ 2 * (e ^ 2 * LP + 2 * ⟪Y, X⟫_ℝ + r ^ 2 * LE)
      + A * (2 * u * -u2 + 2 * ‖U‖ ^ 2) ≤ 0)
    (ht1 : e ^ 2 * (2 * θs * θ1 * r ^ 2 + θs ^ 2 * P1) + A * (2 * u * u1) = 0)
    (ht2 : e ^ 2 * (T * r ^ 2 + 2 * (2 * θs * θ1) * P1 + θs ^ 2 * P2)
      + A * (2 * u1 ^ 2 + 2 * u * u2) ≤ 0) (hr : r ^ 2 = ‖U‖ ^ 2 + u1 ^ 2) :
    (e * θs) ^ 4 * (LP + P2) - 2 * r ^ 2 * (‖θs ^ 2 • Y‖ ^ 2 + (e ^ 2 * (2 * θs * θ1)) ^ 2)
      - 4 * A * u * (⟪θs ^ 2 • Y, U⟫_ℝ + e ^ 2 * (2 * θs * θ1) * u1)
      + (e * θs) ^ 2 * r ^ 2 * (θs ^ 2 * LE + e ^ 2 * T)
      + 2 * A * (e * θs) ^ 2 * r ^ 2 ≤ 0 := by
  have hX := congrArg (fun V ↦ ⟪θs ^ 2 • Y, V⟫_ℝ) hx1
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hX
  refine le_trans (le_of_eq ?_)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (e * θs)) (add_nonpos hx2 ht2))
  rw [← real_inner_self_eq_norm_sq (θs ^ 2 • Y)]
  simp only [real_inner_smul_left, real_inner_smul_right] at hX ⊢
  linear_combination (-2 : ℝ) * hX - 2 * (e ^ 2 * (2 * θs * θ1)) * ht1
    + 2 * A * (e * θs) ^ 2 * hr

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

/-- Cut-off functions in time on the intervals `(t - ρ, t + ρ)`, with derivatives bounded by
`c / ρ` and `c / ρ²`. -/
private theorem exists_time_cutoff : ∃ c : ℝ, 0 ≤ c ∧ ∀ t ρ : ℝ, 0 < ρ →
    ∃ θ θ' θ'' : ℝ → ℝ, θ t = 1 ∧ (∀ s, 0 ≤ θ s) ∧ (∀ s, θ s ≤ 1) ∧
      (∀ s, ρ ≤ |s - t| → θ s = 0) ∧ (∀ s, HasDerivAt θ (θ' s) s) ∧
      (∀ s, HasDerivAt θ' (θ'' s) s) ∧ (∀ s, |θ' s| ≤ c / ρ) ∧ ∀ s, |θ'' s| ≤ c / ρ ^ 2 := by
  obtain ⟨b, b', b'', c, hc, hb0, hbn, hb1, hbz, hbd, hbd', hb', hb''⟩ := exists_bump
  refine ⟨c, hc, fun t ρ hρ ↦ ?_⟩
  have hin (s : ℝ) : HasDerivAt (fun s ↦ (s - t) / ρ) (1 / ρ) s :=
    ((hasDerivAt_id' s).sub_const t).div_const ρ
  refine ⟨fun s ↦ b ((s - t) / ρ), fun s ↦ b' ((s - t) / ρ) / ρ,
    fun s ↦ b'' ((s - t) / ρ) / ρ ^ 2, by simp [hb0], fun s ↦ hbn _, fun s ↦ hb1 _,
    fun s hs ↦ hbz _ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rwa [abs_div, abs_of_pos hρ, one_le_div hρ]
  · exact ((hbd _).comp s (hin s)).congr_deriv (by ring)
  · exact (((hbd' _).comp s (hin s)).div_const ρ).congr_deriv (by ring)
  · simp only [abs_div, abs_of_pos hρ]
    gcongr
    exact hb' _
  · simp only [abs_div, abs_pow, abs_of_pos hρ]
    gcongr
    exact hb'' _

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
private theorem mgradient_eq_zero_of_isLocalMax {f : M → ℝ} {x : M} (h : IsLocalMax f x) :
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
/-- The gradient of the extension is computed term by term. -/
private theorem mgradient_ext (t : ℝ) (z : M) :
    mgradient I (ext S F a t) z =
      ∑ i ∈ F, (a i * Real.exp (S.lam i * t)) • mgradient I (S.φ i) z :=
  BL.mgradient_sum_mul F (fun i ↦ a i * Real.exp (S.lam i * t))
    fun i ↦ ((h.contMDiff i).mdifferentiable (by simp)) z

omit [IsRiemannianManifold I M] in
/-- The time derivative of `∇h` is the gradient of `∂h/∂t`. -/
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
/-- The first derivative in time of the energy. -/
private theorem hasDerivAt_energy (t : ℝ) (z : M) :
    HasDerivAt (fun t ↦ energy S F a t z)
      (2 * ⟪mgradient I (ext S F a t) z, mgradient I (ext S F (fun i ↦ S.lam i * a i) t) z⟫_ℝ
        + 2 * ext S F (fun i ↦ S.lam i * a i) t z
          * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) t z) t := by
  refine ((hasDerivAt_mgradient_ext h F a t z).norm_sq.add
    ((hasDerivAt_ext S F (fun i ↦ S.lam i * a i) t z).pow 2)).congr_deriv ?_
  ring

omit [IsRiemannianManifold I M] in
/-- The second derivative in time of the energy. -/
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
/-- `|∇_M h|²` is smooth on `M` for each time. -/
private theorem contMDiff_norm_sq_mgradient_ext (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ ‖mgradient I (ext S F a t) z‖ ^ 2) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := inferInstanceAs (IsManifold I ∞ M)
  exact contMDiff_norm_sq_mgradient (n := ∞) (contMDiff_ext h F a t)

omit [IsRiemannianManifold I M] in
/-- The energy is smooth on `M` for each time. -/
private theorem contMDiff_energy (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (energy S F a t) :=
  (contMDiff_norm_sq_mgradient_ext h F a t).add
    ((contMDiff_ext h F (fun i ↦ S.lam i * a i) t).pow 2)

omit [IsRiemannianManifold I M] in
/-- The energy is continuous on `ℝ × M`. -/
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
  have hu : ContMDiff I 𝓘(ℝ) 2 (ext S F a s) := (contMDiff_ext h F a s).of_le h2
  have hP : ContMDiff I 𝓘(ℝ) 2 (energy S F a s) := (contMDiff_energy h F a s).of_le h2
  have hη2 : ContMDiff I 𝓘(ℝ) 2 η := hη.contMDiff.of_le h2
  have hηη : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ η y ^ 2) := hη2.pow 2
  have hv2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ext S F a s y ^ 2) := hu.pow 2
  have hf1 := (hηη.mul hP).const_smul (θs ^ 2)
  have hf2 := hv2.const_smul (A₀ / ρ ^ 2)
  have hmd {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) : MDifferentiableAt I 𝓘(ℝ) f w :=
    (hf w).mdifferentiableAt two_ne_zero
  have hsq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
      mgradient I (fun y ↦ f y ^ 2) w = (2 * f w) • mgradient I f w := by
    rw [show (fun y ↦ f y ^ 2) = f * f from funext fun y ↦ sq _,
      mgradient_mul_apply (hmd hf) (hmd hf), two_mul, add_smul]
  have eQ : (fun y ↦ (η y * θs) ^ 2 * energy S F a s y + A₀ / ρ ^ 2 * ext S F a s y ^ 2)
      = θs ^ 2 • ((fun y ↦ η y ^ 2) * energy S F a s)
        + (A₀ / ρ ^ 2) • fun y ↦ ext S F a s y ^ 2 := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [eQ] at hmaxM
  have hPnn : 0 ≤ energy S F a s w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr2 : √(energy S F a s w) ^ 2 = energy S F a s w := Real.sq_sqrt hPnn
  have hr3 : √(energy S F a s w) ^ 2 = ‖mgradient I (ext S F a s) w‖ ^ 2
      + ext S F (fun i ↦ S.lam i * a i) s w ^ 2 := hr2
  -- the derivatives in space at the maximum
  have hx2 := laplaceBeltrami_nonpos_of_isLocalMax (I := I) (hf1.add hf2).contMDiffAt
    BoundarylessManifold.isInteriorPoint hmaxM
  rw [laplaceBeltrami_add I hf1 hf2, laplaceBeltrami_smul I _ (hηη.mul hP),
    laplaceBeltrami_smul I _ hv2, laplaceBeltrami_mul I hηη hP,
    BL.laplaceBeltrami_sq (contMDiff_ext h F a s), laplaceBeltrami_ext h,
    BL.laplaceBeltrami_sq hη.contMDiff, hsq hη2, ← hr2] at hx2
  have hx1 := mgradient_eq_zero_of_isLocalMax (I := I) hmaxM
  rw [mgradient_add_apply (hmd hf1) (hmd hf2), mgradient_smul, mgradient_smul, Pi.smul_apply,
    Pi.smul_apply, mgradient_mul_apply (hmd hηη) (hmd hP), hsq hu, hsq hη2, ← hr2] at hx1
  rw [← hr2] at ht1 ht2
  obtain ⟨hG, hL⟩ := cutoff_bounds hC₀ hc hρ (hη.nonneg w) (hη.le_one w) hθn hθ1 hθ'le hθ''le
    (hη.norm_mgradient_le w) (hη.abs_laplaceBeltrami_le w)
  have hk : 0 < η w * θs := lt_of_le_of_ne (mul_nonneg (hη.nonneg w) hθn) (Ne.symm hk0)
  have hk1 : η w * θs ≤ 1 := (mul_le_of_le_one_right (hη.nonneg w) hθ1).trans (hη.le_one w)
  have hZ := abs_inner_add_mul_le _ (mgradient I (ext S F a s) w) _
    (ext S F (fun i ↦ S.lam i * a i) s w) (a := 2 * (C₀ + c) * (η w * θs) / ρ) (by positivity)
    (Real.sqrt_nonneg _) (hG.trans_eq (by ring)) hr3
  have hboch := energy_bochner h F a hK hbochner s w
  rw [← hr2] at hboch ⊢
  exact bernstein_ineq hρ hρ1 hk hk1 (Real.sqrt_nonneg _) huB hK (by positivity) (by positivity)
    hA₀ hboch hG hL (hZ.trans_eq (by ring)) (combine_at_max hx1 hx2 ht1 ht2 hr3)

omit [IsRiemannianManifold I M] in
/-- The conditions in time at a maximum of `(η_w θ)² |∇_N h|² + A h²`: the first derivative
vanishes and the second one is nonpositive. These are the hypotheses `ht1`, `ht2` of
`energy_at_max`. -/
private theorem time_conditions_at_max (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ)
    {e A s : ℝ} {w : M} {θ θ' θ'' : ℝ → ℝ} (hθd : ∀ r, HasDerivAt θ (θ' r) r)
    (hθd' : ∀ r, HasDerivAt θ' (θ'' r) r)
    (hmax : IsLocalMax (fun r ↦ (e * θ r) ^ 2 * energy S F a r w + A * ext S F a r w ^ 2) s) :
    e ^ 2 * (2 * θ s * θ' s * energy S F a s w + θ s ^ 2
        * (2 * ⟪mgradient I (ext S F a s) w,
            mgradient I (ext S F (fun i ↦ S.lam i * a i) s) w⟫_ℝ
          + 2 * ext S F (fun i ↦ S.lam i * a i) s w
            * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w))
      + A * (2 * ext S F a s w * ext S F (fun i ↦ S.lam i * a i) s w) = 0 ∧
    e ^ 2 * ((2 * θ' s ^ 2 + 2 * θ s * θ'' s) * energy S F a s w
        + 2 * (2 * θ s * θ' s)
          * (2 * ⟪mgradient I (ext S F a s) w,
              mgradient I (ext S F (fun i ↦ S.lam i * a i) s) w⟫_ℝ
            + 2 * ext S F (fun i ↦ S.lam i * a i) s w
              * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w)
        + θ s ^ 2 * (2 * ‖mgradient I (ext S F (fun i ↦ S.lam i * a i) s) w‖ ^ 2
          + 2 * ⟪mgradient I (ext S F a s) w,
              mgradient I (ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s) w⟫_ℝ
          + 2 * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w ^ 2
          + 2 * ext S F (fun i ↦ S.lam i * a i) s w
            * ext S F (fun i ↦ S.lam i * (S.lam i * (S.lam i * a i))) s w))
      + A * (2 * ext S F (fun i ↦ S.lam i * a i) s w ^ 2
          + 2 * ext S F a s w * ext S F (fun i ↦ S.lam i * (S.lam i * a i)) s w) ≤ 0 := by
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
    e ^ 2 * (2 * θ r * θ' r * energy S F a r w + θ r ^ 2 * P1 r)
      + A * (2 * ext S F a r w * ext S F u1 r w) with hG1def
  set Q : ℝ → ℝ := fun r ↦ (e * θ r) ^ 2 * energy S F a r w + A * ext S F a r w ^ 2 with hQdef
  have hG (r : ℝ) : HasDerivAt Q (G1 r) r := by
    have e' : Q = fun r ↦
        e ^ 2 * (θ r ^ 2 * energy S F a r w) + A * ext S F a r w ^ 2 := by
      funext r
      simp only [hQdef]
      ring
    rw [e']
    refine (((((hθd r).pow 2).mul (hasDerivAt_energy h F a r w)).const_mul (e ^ 2)).add
      (((hasDerivAt_ext S F a r w).pow 2).const_mul A)).congr_deriv ?_
    simp only [hG1def, hP1def, hu1def, hu2def, Pi.pow_apply]
    ring
  have hG' : HasDerivAt G1
      (e ^ 2 * ((2 * θ' s ^ 2 + 2 * θ s * θ'' s) * energy S F a s w
        + 2 * (2 * θ s * θ' s) * P1 s + θ s ^ 2 * P2)
        + A * (2 * ext S F u1 s w ^ 2 + 2 * ext S F a s w * ext S F u2 s w)) s := by
    refine (((((((hθd s).const_mul 2).mul (hθd' s)).mul (hasDerivAt_energy h F a s w)).add
      (((hθd s).pow 2).mul (hasDerivAt_deriv_energy h F a s w))).const_mul (e ^ 2)).add
      ((((hasDerivAt_ext S F a s w).const_mul 2).mul
        (hasDerivAt_ext S F u1 s w)).const_mul A)).congr_deriv ?_
    simp only [hP1def, hP2def, hu1def, hu2def, hu3def, Pi.pow_apply, Pi.mul_apply]
    ring
  have ht2 := deriv_deriv_nonpos_of_isLocalMax (hG s).continuousAt hmax
  rw [show deriv Q = G1 from funext fun r ↦ (hG r).deriv, hG'.deriv] at ht2
  exact ⟨hmax.hasDerivAt_eq_zero (hG s), ht2⟩

omit [IsRiemannianManifold I M] in
/-- Bernstein's method on a cylinder of radius `ρ ≤ 1`, given the cut-offs `η` in space and `θ` in
time: the maximum of `(η θ)² |∇_N h|² + A h²`, `A = A₀ / ρ²`, bounds the energy at the centre. -/
private theorem energy_le_of_cutoffs (h : S.IsLaplace I) (F : Finset S.ι) (a : S.ι → ℝ)
    {K C₀ κ c A₀ : ℝ} (hK : 0 ≤ K)
    (hbochner : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x,
      2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ
        - 2 * K * ‖mgradient I f x‖ ^ 2 ≤
      laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x)
    (hC₀ : 0 < C₀) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hA₀ : 2 * K + 8 * (C₀ + c) ^ 2 + (2 * C₀ + 2 * C₀ ^ 2 + 2 * c ^ 2 + 2 * c) < A₀)
    {z : M} {t ρ B : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {η : M → ℝ}
    (hη : IsCutoffAt I C₀ κ z ρ η) {θ θ' θ'' : ℝ → ℝ} (hθt : θ t = 1) (hθn : ∀ s, 0 ≤ θ s)
    (hθ1 : ∀ s, θ s ≤ 1) (hθz : ∀ s, ρ ≤ |s - t| → θ s = 0)
    (hθd : ∀ s, HasDerivAt θ (θ' s) s) (hθd' : ∀ s, HasDerivAt θ' (θ'' s) s)
    (hθ'le : ∀ s, |θ' s| ≤ c / ρ) (hθ''le : ∀ s, |θ'' s| ≤ c / ρ ^ 2)
    (hbd_u : ∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) :
    energy S F a t z ≤ (64 * (C₀ + c) ^ 2 + A₀) * (B / ρ) ^ 2 := by
  have hA₀0 : 0 < A₀ := lt_of_le_of_lt (by positivity) hA₀
  set A := A₀ / ρ ^ 2 with hAdef
  have : 0 < A := by positivity
  set Q : ℝ × M → ℝ := fun p ↦
    (η p.2 * θ p.1) ^ 2 * energy S F a p.1 p.2 + A * ext S F a p.1 p.2 ^ 2 with hQdef
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun x ↦ (hθd x).continuousAt
  have hQcont : Continuous Q := by
    have h1 : Continuous fun p : ℝ × M ↦ η p.2 := hη.contMDiff.continuous.comp continuous_snd
    have h3 : Continuous fun p : ℝ × M ↦ θ p.1 := hθc.comp continuous_fst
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
    refine le_trans ?_ (hmax htz)
    simp only [hQdef, h1, hθt, mul_one, one_pow, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  refine hcentre.trans ?_
  by_cases hk0 : η w * θ s = 0
  · have h1 : ext S F a s w ^ 2 ≤ B ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le huB) (le_of_abs_le huB)
    calc Q (s, w) = A * ext S F a s w ^ 2 := by simp [hQdef, hk0]
      _ ≤ A * B ^ 2 := by gcongr
      _ = A₀ * (B / ρ) ^ 2 := by rw [hAdef]; ring
      _ ≤ (64 * (C₀ + c) ^ 2 + A₀) * (B / ρ) ^ 2 := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  have hηw : η w ≠ 0 := left_ne_zero_of_mul hk0
  have hθs : θ s ≠ 0 := right_ne_zero_of_mul hk0
  have hwball : dist w z < ρ := by
    rw [dist_comm]
    exact lt_of_not_ge fun hge ↦ hηw (hη.eq_zero w hge)
  have hsball : |s - t| < ρ := lt_of_not_ge fun hge ↦ hθs (hθz s hge)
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
  obtain ⟨ht1, ht2⟩ := time_conditions_at_max h F a hθd hθd' (by simpa only [hQdef] using hmaxR)
  exact energy_at_max h F a hK hbochner hC₀ hc hA₀ hρ hρ1 hη (hθn _) (hθ1 _) (hθ'le _)
    (hθ''le _) hk0 huB hmaxM ht1 ht2

/-- **The gradient estimate (3.3)** for the harmonic extension, on the cylinder of centre `(z, t)`
and radius `ρ`: `|∇_N h(z, t)| ≤ C ((1 + ρ) / ρ) sup |h|`. The constant depends only on `M`. -/
theorem exists_energy_le (h : S.IsLaplace I) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Finset S.ι) (a : S.ι → ℝ) (z : M) (t ρ B : ℝ), 0 < ρ →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      energy S F a t z ≤ (C * ((1 + ρ) / ρ) * B) ^ 2 := by
  obtain ⟨K, hK, hbochner⟩ := BL.exists_bochner I M
  obtain ⟨C₀, κ, hC₀, hκ, -, hcut⟩ := exists_isCutoffAt I M
  obtain ⟨c, hc, htime⟩ := exists_time_cutoff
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
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ w s, dist z w ≤ ρ → |s - t| ≤ ρ → |ext S F a s w| ≤ B) →
      energy S F a t z ≤ (C * (B / ρ)) ^ 2 := by
    intro ρ hρ hρ1 hbd
    obtain ⟨η, hη⟩ := hcut z ρ hρ hρ1
    obtain ⟨θ, θ', θ'', hθt, hθn, hθ1, hθz, hθd, hθd', hθ'le, hθ''le⟩ := htime t ρ hρ
    rw [mul_pow, hC2]
    exact energy_le_of_cutoffs h F a hK hbochner hC₀ hκ.le hc (by rw [hA₀def]; exact lt_add_one _)
      hρ hρ1 hη hθt hθn hθ1 hθz hθd hθd' hθ'le hθ''le hbd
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
