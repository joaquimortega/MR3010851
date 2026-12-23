# M14 — `Final.lean`
Depends on everything. Follow the pattern of `BL.Manifold.Main` in the sibling project (`../MR2956935/BeurlingLandau/Manifold/Main.lean`).
1. `spectralSpace_eq`. `(≤)`: a smooth `u` with `BL.laplacian I u = -l u`, `0 ≤ l ≤ L`: `BL.laplacian_eq` turns it into `laplaceBeltrami`; `√l ≤ √L`, `l = (√l)²`, so `u ∈ bandlimited I M √L = S.E √L` (`IsLaplace.E_eq`). `(≥)`: `S.E √L` is spanned by `φ_i`, `s_i ≤ √L`, `l = s_i²`.
2. `gradNorm_eq`: `|∇f|² = ∑g^{ij}∂_if∂_jf` at the centre of the chart; `BL.metricMatrix_eq` and the formula of `TauCeti` for `mgradient` in coordinates (`Gradient/Coordinates`).
3. Each theorem: `obtain rfl := isVolume_iff.1 hV`, `obtain ⟨S, h⟩ := BL.exists_isLaplace I M`, rewrite `spectralSpace_eq h`; for `IsCarleson` and `IsLogvinenkoSereda` only `L ≥ 1 ≥ 0` matters, so use a congruence lemma. `lemma44` has no `V`: use `borel`/`riemannianVolume I M`.
   `corollary33`: for a general `[Nonempty M]` from M04.5. `measure_zeros` from M10.2.

## Implementation notes
* The hypothesis `hf` of `gradNorm_eq` is not used: both sides are `0` in the junk cases, and the Tau Ceti formula `inner_mgradient_eq_matrixBilinearForm` holds for every function. The statement is frozen, so the unused variable warning remains.
