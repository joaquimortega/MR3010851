# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `CLSSolution` exactly as in `CLSChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../CLSChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from `CarlesonLS/Defs.lean`, `CarlesonLS/BL/Defs.lean` and `CarlesonLS/BL/Coordinates.lean`) and the statements of `CarlesonLS/Final.lean` with `sorry`. Generated. |
| `../CLSSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build CLSChallenge
lake env lean --run scripts/CompareModules.lean CLSChallenge CarlesonLS.BL.Defs CarlesonLS.BL.Coordinates CarlesonLS.Defs CarlesonLS.Final
scripts/run_comparator.sh
```

The last command runs all the theorems together. With parts, for example `scripts/run_comparator.sh Final.theorem11 Final.theorem12,Final.theorem42`,
it makes one run for each part and joins the logs.

If the kernel check runs out of memory, `scripts/KernelProfile.lean` finds the expensive proof: comparator sees the bodies of all the definitions, and a build does not.

The third command is a quick comparison of the constants. `lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only
needed when `.lake/packages` is a symlink to a directory outside the project.

**What is not in the list.** The Laplacian, the volume and `E_L` of these statements are defined in coordinates with Mathlib only. The results
that are stated for a spectral system on `M` (the intermediate results and `CarlesonLS/Remarks.lean`) use the Riemannian metric tools of
Tau Ceti, so they are not in this file. They are checked by Lean with the rest of the project, with the same three axioms.
