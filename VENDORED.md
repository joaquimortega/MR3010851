# Vendored files

The files `CarlesonLS/BL/**/*.lean` are copied from the project `BeurlingLandau`, the formalization of J. Ortega-Cerdà and B. Pridhnani, *Beurling–Landau's density on compact manifolds* (J. Funct. Anal. 263 (2012); MR2956935),
repository `joaquimortega/MR2956935`, commit `fdc4a0f`, Apache-2.0, by the same author. The namespace `BL` is kept. Only the names of the modules changed (`BeurlingLandau.X` is `CarlesonLS.BL.X` here), and in one file the statements:

* `Kernel.lean`: Lemma 1 was proved for smooth multipliers. The proof uses only a Fourier representation with integrable tails; this is now the definition `BL.HasFourierTail`, with `hasFourierTail_of_decay`, `IsMultiplier.hasFourierTail` and
  `kernel_decay_of_hasFourierTail`. The Riesz kernels of Section 5, whose multipliers are not smooth, need it.
