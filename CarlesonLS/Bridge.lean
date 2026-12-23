/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CarlesonLS.BL.Manifold.Bridge
public import CarlesonLS.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Coordinates

/-!
# The spaces and the gradient of the paper, in coordinates and in Tau Ceti

The space `CLS.spectralSpace` and the function `CLS.gradNorm` are defined in coordinates, with
definitions of Mathlib only. Here they are compared with the space of a spectral system for the
Laplace–Beltrami operator and with the gradient of Tau Ceti, which are used in the proofs.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold Riemannian.Tensor
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace Gradient

namespace CLS

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The space `E_L` in coordinates is the space of the spectral system. -/
theorem spectralSpace_eq {S : BL.SpectralSystem M (riemannianVolume I M)} (h : S.IsLaplace I)
    {L : ℝ} (hL : 0 ≤ L) : spectralSpace I M L = S.E (√L) := by
  have hsq : √L ^ 2 = L := Real.sq_sqrt hL
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro u ⟨hu, l, hl0, hlL, heig⟩
    rw [h.E_eq]
    refine Submodule.subset_span ⟨hu, √l, Real.sqrt_nonneg _, Real.sqrt_le_sqrt hlL, fun x ↦ ?_⟩
    rw [Real.sq_sqrt hl0, ← BL.laplacian_eq hu]
    exact heig x
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.subset_span ⟨h.contMDiff i, S.lam i ^ 2, sq_nonneg _,
      (pow_le_pow_left₀ (S.lam_nonneg i) hi 2).trans_eq hsq, fun x ↦ ?_⟩
    rw [BL.laplacian_eq (h.contMDiff i)]
    exact h.laplaceBeltrami_eq i x

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The norm of the gradient in coordinates. -/
theorem gradNorm_eq (f : M → ℝ) (x : M) :
    gradNorm I f x = ‖mgradient I f x‖ := by
  set e := (finBasis ℝ E).euclideanEquivL with he
  set y := e (extChartAt I x x)
  have hsy : e.symm y = extChartAt I x x := e.symm_apply_apply _
  have htgt : e.symm y ∈ (extChartAt I x).target := hsy ▸ mem_extChartAt_target x
  have hx : chartInvMap (I := I) x y = x := by
    rw [chartInvMap_apply, ← he, hsy, extChartAt_to_inv]
  have hgrad : ∀ i, ∇ (fun z ↦ f (chartInvMap (I := I) x z)) y i =
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) (finBasis ℝ E i) := by
    intro i
    have h1 : ∇ (fun z ↦ f (chartInvMap (I := I) x z)) y i =
        ⟪∇ ((f ∘ (extChartAt I x).symm) ∘ e.symm) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      simp only [chartInvMap_apply, Function.comp_def, he]
    rw [h1, gradient, InnerProductSpace.toDual_symm_apply,
      Module.Basis.fderiv_comp_euclideanEquivL_symm_single, ← he, hsy]
  have key := inner_mgradient_eq_matrixBilinearForm (I := I) x (u := f) (v := f) htgt
  rw [hx, real_inner_self_eq_norm_sq, PDE.matrixBilinearForm_apply] at key
  have hG : chartInvGramMatrix (I := I) x x = (BL.metricMatrix I x (extChartAt I x x))⁻¹ := by
    rw [BL.metricMatrix_eq x (mem_extChartAt_target x), extChartAt_to_inv,
      chartInvGramMatrix_def]
  rw [gradNorm, ← Real.sqrt_sq (norm_nonneg (mgradient I f x)), key, hG]
  congr 1
  simp only [dotProduct, Matrix.mulVec, hgrad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end CLS
