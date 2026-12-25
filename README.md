# Undecidability of strict stability for two positive rational matrices

This repository contains a Lean 4 proof that no algorithm decides whether two strictly positive rational matrices have joint spectral radius less than one. This holds in every sufficiently large fixed dimension, even when all products are uniformly bounded and every periodic switching signal gives exponential decay.

The formalization accompanies the following paper. Result numbers below refer to it.

> Jun Liu. *Undecidability of strict stability for two positive rational matrices*. Zenodo preprint, 23 December 2026. [doi:10.5281/zenodo.25552672](https://doi.org/10.5281/zenodo.25552672). Also [hexagon:2612.06421v1](https://hexagonmath.org/2612.06421v1) ([PDF](paper/strict-jsr-undecidability-2612.06421v1.pdf)).

## Main theorems

All names are in the namespace `StrictStability`. [Results.lean](Results.lean) prints the statements and their principal definitions.

* [`main_reduction`](StrictStability/Main.lean) (Theorem 1.1). For one fixed order, a computable map sends each program to two rational matrices. All their products have norm at most 3, and every nonempty product is Schur. The joint spectral radius is less than one if the program halts and equals one otherwise.
* [`local_lines`](StrictStability/Local.lean) (Theorem 1.2 and Corollary 7.1). In every sufficiently large order, one matrix can be fixed while the other depends affinely on a dyadic parameter. Both have the same prescribed row sums and the same prescribed column sums, with four distinct exceptional indices, and their entries can be arbitrarily close to those of the averaging matrix in relative error. Deciding strict stability from the parameter is complete for computably enumerable problems. For the strictly stable pairs, no computable function of the parameter's bit length bounds the length at which all products contract, and none gives a positive lower bound on the gap between the joint spectral radius and one.
* [`overlap_iff`](StrictStability/Overlap.lean) (Proposition 1.3). Suppose an exceptional row and an exceptional column share an index, and every entry is within relative error 1/16 of the averaging entry. Then strict stability holds exactly when the two sums at a shared index lie on opposite sides of one.
* [`program_input`](StrictStability/ProgramInput.lean). For each rational tolerance between zero and one, a primitive recursive map sends a program and its input to two strictly positive rational matrices of one fixed order. The joint spectral radius is less than one if the program halts on that input and equals one otherwise.
* [`Folding.clock_family`](StrictStability/FoldingDetector.lean) (Proposition 2.2). There are pairs of strictly positive rational matrices of order 27,648 with joint spectral radius one for which every nonempty product is Schur. These pairs detect paperfolding sequences. The undecidability construction uses a larger order.

## Build and check

The project uses [Lean 4.35.0](lean-toolchain) and mathlib v4.35.0. The [manifest](lake-manifest.json) pins all dependencies. With [Elan](https://github.com/leanprover/elan) installed, run these commands from the project root.

```sh
lake exe cache get
lake build
lake env lean -j2 -DwarningAsError=true Results.lean
lake env lean -j2 -DwarningAsError=true Examples.lean
lake env lean -j2 -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v StrictStability
```

* [Audit.lean](Audit.lean) checks that the 4,801 declarations in the 154 project modules use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* [Examples.lean](Examples.lean) tests the finite stability criterion on two small families.
* The last command replays the proofs in the Lean kernel, including all imported dependencies.
* [verification.txt](verification.txt) records the output of these checks.

Lean also proves the 510 coefficient comparisons used for the paperfolding detector. The script [verify_folding.py](verify_folding.py) checks them independently in exact rational arithmetic. It needs Python 3.10 or later and only the standard library.

```sh
python3 verify_folding.py
```

## Definitions

* `word A w` is the product of the matrices in the order given by `w`. The empty product is the identity.
* `peak A n` is the largest maximum absolute row-sum norm among the products of length `n`. `jsr A` is the infimum of `peak A n ^ (1/n)` over positive `n`, and [`peak_root_limit`](StrictStability/GrowthLimit.lean) proves that these roots converge to it.
* `Schur P` means that every point of the complex spectrum of `P` has modulus less than one.
* `RationalFamily.Data m d` stores `m` nonnegative rational matrices of order `d` as natural numerators with a common positive denominator.
* Programs are mathlib's partial recursive codes, `Nat.Partrec.Code`. `Halts c` means that `c` halts on input zero.
* Completeness for computably enumerable problems uses computable many-one reductions.
* A dyadic input `(a, b)` represents `min(a+1, 2^b) / 2^b`, so every dyadic number in (0, 1] occurs.

## Proof map

| Result | Lean proof |
| --- | --- |
| Strict stability and recognition | [Finite contraction and exponential decay](StrictStability/Growth.lean), [limit of the roots](StrictStability/GrowthLimit.lean), [recognition](StrictStability/Recognition.lean), [halting completeness](StrictStability/Decision.lean) |
| Theorem 1.1, undecidability | [Statements](StrictStability/Statements.lean), [dyadic inputs](StrictStability/Affine.lean), [graph and decoder](StrictStability/Reduction.lean), [unconditional results](StrictStability/Main.lean) |
| Theorem 1.2, prescribed row and column sums | [Fixed order](StrictStability/UniformOrder.lean), [larger orders](StrictStability/Padding.lean), [fixed sums](StrictStability/Local.lean) |
| Substochastic families and Proposition 1.3 | [Two-step test](StrictStability/Substochastic.lean), [overlap criterion](StrictStability/Overlap.lean) |
| Lemma 2.1, paperfolding factors | [Window uniqueness](StrictStability/Paperfolding.lean), [two-sided phases](StrictStability/Dyadic.lean), [primitive recursive test](StrictStability/FactorPrimrec.lean) |
| Proposition 2.2, paperfolding detector | [Six rows](StrictStability/SixRows.lean), [rational polynomial pair](StrictStability/RationalFolding.lean), [positive family](StrictStability/PositiveFolding.lean), [evaluation](StrictStability/PolynomialComputation.lean), [detector](StrictStability/FoldingDetector.lean) |
| Proposition 2.3, graphs to matrices | [Graph matrices](StrictStability/GraphFamilies.lean), [graph inputs](StrictStability/GraphInput.lean), [uniform translation including empty edge sets](StrictStability/GraphSearch.lean) |
| Lemma 3.1, queue encoding | [Primitive recursion](StrictStability/CounterPrimitive.lean), [finite instructions](StrictStability/CounterCompiler.lean), [universal search](StrictStability/CounterSearch.lean), [finite registers and states](StrictStability/CounterFinite.lean), [unmarked finite tables](StrictStability/QueueLemma.lean) |
| Proposition 4.1 and Lemmas 4.2–4.5, phases | [Synchronization](StrictStability/PhaseSync.lean), [recentering and residue coverage](StrictStability/PhaseCoverage.lean), [parity comparison](StrictStability/Phase.lean), [depths](StrictStability/PhaseDepths.lean), [two-sided directives](StrictStability/PhaseChoice.lean), [witness times](StrictStability/PhaseWitness.lean) |
| Proposition 5.1 and Lemma 6.1, simulation | [Unmarked simulation](StrictStability/SimUnmarked.lean), [queue input](StrictStability/CounterMarked.lean), [finite graph](StrictStability/SimFinite.lean), [extraction](StrictStability/SimExtract.lean), [construction](StrictStability/SimRealize.lean), [universal marked graph](StrictStability/Simulation.lean) |
| Proposition 6.2, markers and tracks | [Marker estimates](StrictStability/Marker.lean), [periodic paths](StrictStability/MarkerPeriod.lean), [quadratic coefficients](StrictStability/EdgePolynomial.lean), [track limits](StrictStability/EncodedTracks.lean) |
| Lemma 6.3, binary encoding | [Walsh basis](StrictStability/CodingWalsh.lean), [parameter selection](StrictStability/CodingExistence.lean), [transfer](StrictStability/CodingTransfer.lean), [uniform binary encoding](StrictStability/CodingLemma.lean) |
| Proposition 6.4, uniform order | [Uniform order](StrictStability/UniformOrder.lean), [assembly](StrictStability/Assembly.lean) |
| Lemma 6.5, margin transfer | [Insertion and compression](StrictStability/Through.lean), [rational affine transfer](StrictStability/MarginTransfer.lean) |
| Section 6.6, fixed margins | [Row and column sums](StrictStability/Margins.lean), [entry tolerances](StrictStability/MarginBound.lean), [main reduction](StrictStability/Local.lean) |
| Section 7.2 and Corollary 7.1, consequences | [Length and gap in reduced bit length](StrictStability/Consequences.lean), [promises, equality and nonattainment](StrictStability/FullConsequences.lean) |
| Lemma A.1, folding identity | [Folding identity](StrictStability/FoldingIdentity.lean), [symmetric square](StrictStability/FoldingSquare.lean), [simple factors](StrictStability/SimpleFactor.lean) |
| Lemma A.2, coefficient bounds | [510 integer checks](StrictStability/FoldingCheck.lean), [cyclic inequalities](StrictStability/Folding.lean), [local coefficients](StrictStability/FoldingJets.lean), [log spectral radius](StrictStability/FoldingRadius.lean), [analytic expansion](StrictStability/FoldingExpansion.lean) |
| Lemmas A.3 and A.4, cuts and loss | [Cuts](StrictStability/FoldingCuts.lean), [remainder estimates](StrictStability/FoldingRemainder.lean), [strict loss](StrictStability/FoldingLoss.lean), [forbidden starts](StrictStability/FoldingLanguage.lean), [matrix comparison](StrictStability/FoldingComparison.lean) |

## Scope

* The theorems prove that the matrices exist. The library does not print them or compute the dimension threshold.
* Computation is modeled by partial recursive codes, evaluated by a fixed finite counter program. There is no compiler from a particular Turing machine syntax.
* The paperfolding detector uses its own rational change of basis and a fixed positive rational rescaling of the parameter. The numerical bounds for the explicit basis in Appendix A are not formalized.

## Use of AI

The author used OpenAI's ChatGPT and Codex to obtain the results and formalize the proofs in Lean. The author has not yet reviewed the full argument.
