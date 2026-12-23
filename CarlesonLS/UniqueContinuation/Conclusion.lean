/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.UniqueContinuation.Identities
public import CarlesonLS.ZeroSet

/-!
# Unique continuation for the reduced problem

The doubling property of `H` and the flatness of `u` at `0` show that `H` vanishes somewhere, hence
that `u = 0` near `0`.
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace Gradient

namespace CLS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option hygiene false in
local notation "X" => EuclideanSpace ℝ ι

namespace Reduced

variable {M : X → X →L[ℝ] X} {V u : X → ℝ} {r C : ℝ} (h : Reduced M V u r C)
include h

/-- If `H` vanishes at `s > 0`, then `u` vanishes on the ball of radius `√s`. -/
lemma eventually_eq_zero_of_intH_eq_zero {s : ℝ} (hs0 : 0 < s) (hs : s < r ^ 2)
    (h0 : h.intH s = 0) : ∀ᶠ x in 𝓝 (0 : X), u x = 0 := by
  have i1 := h.adm_u_sq.integrable h hs two_ne_zero
  have i2 := ((h.adm_muF.mul h h.adm_u_sq).integrable h hs two_ne_zero).const_mul 2
  have hnn : ∀ x : X, 0 ≤ u x ^ 2 * wt s 2 x := fun x ↦
    mul_nonneg (sq_nonneg _) (wt_nonneg _ _ _)
  have hle : ∫ x, u x ^ 2 * wt s 2 x ≤ 0 := by
    have : ∫ x, u x ^ 2 * wt s 2 x ≤ 2 * h.intH s := by
      rw [intH, ← integral_const_mul]
      refine integral_mono i1 i2 fun x ↦ ?_
      by_cases hw : wt s 2 x = 0
      · simp [hw]
      have hx := h.norm_lt_of_wt hs two_ne_zero hw
      have h8 : u x ^ 2 ≤ 2 * (muF M x * u x ^ 2) := by
        have := mul_le_mul_of_nonneg_right (h.muF_bounds hx).1 (sq_nonneg (u x))
        linarith
      exact (mul_le_mul_of_nonneg_right h8 (wt_nonneg _ _ _)).trans_eq (by ring)
    linarith
  have hae : (fun x ↦ u x ^ 2 * wt s 2 x) =ᵐ[volume] fun _ ↦ 0 :=
    (integral_eq_zero_iff_of_nonneg hnn i1).1 (le_antisymm hle (integral_nonneg hnn))
  have hc : Continuous fun x ↦ u x ^ 2 * wt s 2 x :=
    (h.continuous_u.pow 2).mul (continuous_wt s 2)
  have heq := Measure.eq_of_ae_eq hae hc continuous_const
  filter_upwards [ball_mem_nhds (0 : X) (Real.sqrt_pos.2 hs0)] with x hx
  rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)] at hx
  have h1 : u x ^ 2 * wt s 2 x = 0 := congr_fun heq x
  have h2 : wt s 2 x ≠ 0 := by
    rw [wt_of_le 2 hx.le]
    exact pow_ne_zero _ (sub_pos.2 hx).ne'
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- The hypotheses of the lemma on the frequency, if `H` does not vanish. -/
lemma frequencyData (hpos : ∀ s ∈ Ioc 0 (r ^ 2 / 2), 0 < h.intH s) :
    FrequencyData (2 + Fintype.card ι / 2)
      (C * (72 * Fintype.card ι + 150) + 6 * C + 3 * Fintype.card ι * C) (r ^ 2 / 2)
      h.intH h.intD h.intK h.intY h.intG
      (fun s ↦ 2 * ∫ x, muF M x * u x ^ 2 * wt s 1 x)
      (fun s ↦ 3 * ∫ x, qF M u x * wt s 2 x)
      (fun s ↦ 3 * ∫ x, V x * u x ^ 2 * wt s 2 x) := by
  have hC := h.C_nonneg
  have hr := h.r_pos
  have hr1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le h.r_le_one
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hlt : ∀ s ∈ Ioc 0 (r ^ 2 / 2), s < r ^ 2 := fun s hs ↦
    hs.2.trans_lt (half_lt_self (pow_pos hr 2))
  have h1 : 0 ≤ C * (72 * Fintype.card ι + 150) := by positivity
  have h2 : 0 ≤ 3 * Fintype.card ι * C := by positivity
  refine
    { a_nonneg := by positivity
      C_nonneg := by positivity
      s₀_pos := by positivity
      s₀_le_one := by linarith
      hasDerivAt_H := fun s hs ↦ h.hasDerivAt_intH (hlt s hs)
      hasDerivAt_D := fun s hs ↦ h.hasDerivAt_intD (hlt s hs)
      hasDerivAt_K := fun s hs ↦ h.hasDerivAt_intK (hlt s hs)
      H_pos := hpos
      D_nonneg := fun s hs ↦ h.intD_nonneg (hlt s hs)
      G_nonneg := fun s hs ↦ h.intG_nonneg (hlt s hs)
      energy := fun s hs ↦ h.intD_sub_intK (hlt s hs)
      deriv_H := fun s hs ↦ ?_
      deriv_D := fun s hs ↦ ?_
      abs_K := fun s hs ↦ ?_
      abs_deriv_K := fun s hs ↦ ?_
      cauchy_schwarz := fun s hs ↦ h.intY_sq_le (hlt s hs) }
  · refine (h.abs_deriv_intH_sub hs.1.le (hlt s hs)).trans ?_
    have := h.intH_nonneg (hlt s hs)
    gcongr
    linarith
  · have hs1 : s ≤ 1 := by linarith [hs.2]
    refine (h.abs_deriv_intD_sub hs.1.le hs1 (hlt s hs)).trans ?_
    have := h.intH_nonneg (hlt s hs)
    have := h.intD_nonneg (hlt s hs)
    gcongr
    linarith
  · refine (h.abs_intK_le hs.1.le (hlt s hs)).trans ?_
    have := h.intH_nonneg (hlt s hs)
    have := hs.1.le
    gcongr
    linarith
  · refine (h.abs_deriv_intK_le (hlt s hs)).trans ?_
    have := h.intH_nonneg (hlt s hs)
    gcongr
    linarith

/-- If `u` is flat at `0`, then `H(s) = O(s^n)`. -/
lemma exists_intH_le (hflat : IsFlatAt u 0) (n : ℕ) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, h.intH s ≤ K * s ^ n := by
  obtain ⟨c, hc⟩ := (hflat n).bound
  obtain ⟨ε, hε, hεu⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨2 * c ^ 2 * volume.real (closedBall (0 : X) 1), min (min (ε ^ 2) (r ^ 2)) 1,
    lt_min (lt_min (pow_pos hε 2) (pow_pos h.r_pos 2)) one_pos, fun s hs ↦ ?_⟩
  obtain ⟨hs0, hs1⟩ := hs
  rw [lt_min_iff, lt_min_iff] at hs1
  obtain ⟨⟨hsε, hsr⟩, hs1⟩ := hs1
  have hi : Integrable ((closedBall (0 : X) 1).indicator fun _ ↦ 2 * c ^ 2 * s ^ n) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hle : h.intH s ≤ ∫ x, (closedBall (0 : X) 1).indicator (fun _ ↦ 2 * c ^ 2 * s ^ n) x := by
    refine integral_mono ((h.adm_muF.mul h h.adm_u_sq).integrable h hsr two_ne_zero) hi
      fun x ↦ ?_
    by_cases hw : wt s 2 x = 0
    · simp only [hw, mul_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _
    have hx := h.norm_lt_of_wt hsr two_ne_zero hw
    have hxs : ‖x‖ ^ 2 < s := by
      by_contra! hlt
      exact hw (wt_eq_zero two_ne_zero hlt)
    have hxε : ‖x‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le (hxs.trans hsε)
    have hx1 : x ∈ closedBall (0 : X) 1 :=
      mem_closedBall_zero_iff.2 (hx.le.trans h.r_le_one)
    rw [indicator_of_mem hx1]
    have hu : |u x| ≤ c * ‖x‖ ^ n := by
      simpa using hεu (y := x) (by simpa using hxε)
    have hu2 : u x ^ 2 ≤ c ^ 2 * s ^ n := by
      refine (sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2).trans ?_
      rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hxs.le n) (sq_nonneg _)
    have hw1 : wt s 2 x ≤ 1 := by
      simpa using wt_le hs1.le zero_le_one 2 x
    have h1 := mul_le_mul (h.muF_bounds hx).2 hu2 (sq_nonneg _) zero_le_two
    have h2 := mul_le_mul h1 hw1 (wt_nonneg _ _ _) (by positivity)
    linarith
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at hle
  linarith

/-- **Strong unique continuation** for the reduced problem. -/
theorem eventually_eq_zero (hflat : IsFlatAt u 0) : ∀ᶠ x in 𝓝 (0 : X), u x = 0 := by
  have hr2 : 0 < r ^ 2 := pow_pos h.r_pos 2
  have hlt : ∀ s ∈ Ioc 0 (r ^ 2 / 2), s < r ^ 2 := fun s hs ↦
    hs.2.trans_lt (half_lt_self hr2)
  by_cases hz : ∃ s ∈ Ioc 0 (r ^ 2 / 2), h.intH s = 0
  · obtain ⟨s, hs, h0⟩ := hz
    exact h.eventually_eq_zero_of_intH_eq_zero hs.1 (hlt s hs) h0
  push Not at hz
  have hpos : ∀ s ∈ Ioc 0 (r ^ 2 / 2), 0 < h.intH s := fun s hs ↦
    (h.intH_nonneg (hlt s hs)).lt_of_ne' (hz s hs)
  obtain ⟨Λ, c, hc, hΛ⟩ := (h.frequencyData hpos).exists_rpow_le
  obtain ⟨n, hn⟩ := exists_nat_gt Λ
  obtain ⟨K, δ, hδ, hK⟩ := h.exists_intH_le hflat n
  have htend : Tendsto (fun s : ℝ ↦ K * s ^ ((n : ℝ) - Λ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 ((n : ℝ) - Λ)
      (Or.inr (sub_pos.2 hn).le)).tendsto
    rw [Real.zero_rpow (sub_pos.2 hn).ne'] at h1
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul K
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, c ≤ K * s ^ ((n : ℝ) - Λ) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (half_pos hr2))] with s hs
    have hs0 : 0 < s := hs.1
    have hsm := lt_min_iff.1 hs.2
    have h1 := (hΛ s ⟨hs0, hsm.2.le⟩).trans (hK s ⟨hs0, hsm.1⟩)
    rw [Real.rpow_sub hs0, Real.rpow_natCast, ← mul_div_assoc,
      le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)]
    exact h1
  exact absurd (ge_of_tendsto htend hev) (not_le.2 hc)

end Reduced

end CLS
