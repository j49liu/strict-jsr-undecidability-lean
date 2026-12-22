# Undecidability of strict stability for two positive rational matrices

Lean 4 formalization of Jun Liu's paper of the same title. Section 8 of the manuscript explains how the mathematical statements correspond to the Lean proofs.

**Can an algorithm decide whether the joint spectral radius of two strictly positive rational matrices is less than one?** In every sufficiently large fixed dimension, the answer is no. This holds even when all products are uniformly bounded and every periodic switching signal gives exponential decay.

Both matrices can have the same prescribed row sums and the same prescribed column sums. In each list one sum exceeds one and another falls short by the same amount. Near the averaging matrix, the positions of those sums matter.

- With four distinct indices, the problem remains undecidable. Only one dyadic parameter of the second matrix varies.
- If an exceptional row and column share an index, the pair is strictly stable exactly when the two sums lie on opposite sides of one, provided the entries are within relative error $1/16$ of $1/d$ in dimension $d$.

Start with [the main theorem](StrictStability/Local.lean) and [the overlap test](StrictStability/Overlap.lean), or go directly to the [build instructions](#build-and-check) or the [proof map](#correspondence-with-the-manuscript).

## Main declarations

The names below omit the prefix `StrictStability.`.

* [Local.lean](StrictStability/Local.lean) proves `local_lines`. It fixes a lower bound on dimension before quantifying over the target dimension, the rational relative tolerance and the rational size of the excess. The predicate `Margins.Prescribed` uses an injection from four indices to specify the exceptional rows and columns simultaneously for both letters and every parameter. The predicate `Affine.LineConclusions` gives the product bounds, decision results and both obstructions in reduced bit length on that same line.
* [Overlap.lean](StrictStability/Overlap.lean) proves `overlap_iff`. The row with excess is indexed by `i` and the row with deficit by `j`. The corresponding column indices are `k` and `l`. When the two pairs intersect and every entry lies within relative error 1/16 of the averaging entry, strict stability is equivalent to `i = l ∨ j = k`.
* [Main.lean](StrictStability/Main.lean) proves the underlying fixed-order simulation, including `main_reduction` for Theorem 1.1. [UniformOrder.lean](StrictStability/UniformOrder.lean) retains the dimension of the binary encoding before the tolerance is chosen.
* [ProgramInput.lean](StrictStability/ProgramInput.lean) gives the direct statement `program_input`. For each rational tolerance between zero and one, it fixes a dimension and a primitive recursive translation of a program and input into two rational matrices. The joint spectral radius is strictly below one exactly on halting. Otherwise it is one.
* [FullConsequences.lean](StrictStability/FullConsequences.lean) defines `AllConclusions`. Its `lines` field fixes one order, one table of three endpoint matrices and one positive integer scale before quantifying over programs or parameters. The entry bounds, product bounds, decision results and both obstructions in reduced bit length hold together on that line.
* [FoldingDetector.lean](StrictStability/FoldingDetector.lean) proves `Folding.clock_family`. It gives a separate pair of order 27,648 with radius one and no attaining word, together with a bound on overlapping forbidden blocks. The dimension 27,648 belongs to the detector. The final undecidability construction uses a larger order.

## Build and check

The [manifest](lake-manifest.json) pins mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` for Lean 4.35.0. Run the following commands from this directory with Elan installed. The cache command can be skipped when the pinned mathlib build is available.

```sh
lake exe cache get
lake build
lake env lean -j2 -DwarningAsError=true Examples.lean
lake env lean -j2 -DwarningAsError=true Results.lean
lake env lean -j2 -DwarningAsError=true Audit.lean
lake env leanchecker -v StrictStability
lake env leanchecker --fresh -v StrictStability
```

[StrictStability.lean](StrictStability.lean) imports every proof file. Lake treats warnings as errors. [Examples.lean](Examples.lean) tests two small families. [Results.lean](Results.lean) prints the theorem statements, the principal definitions and selected axiom dependencies. [Audit.lean](Audit.lean) checks all project declarations against the allowlist `propext`, `Classical.choice`, `Quot.sound`. The fresh kernel replay includes imported dependencies. The [verification record](verification.txt) includes the source fingerprint, theorem statements, and audit and replay results.

The audit covers 4,801 declarations across 154 project modules. The library uses Lean and mathlib and imports no proof code from the other preprints.

### Independent coefficient check

Lean proves all 510 coefficient comparisons in Appendix A. To reproduce the comparisons independently, run [verify_folding.py](verify_folding.py) with Python 3.10 or later. It uses only the standard library.

```sh
python3 verify_folding.py
```

## What the statements mean

* `word A w` multiplies the matrices in displayed order. The empty product is the identity. `peak A n` maximizes the maximum absolute row-sum norm over **all** words of length $n$. The infimum of $\operatorname{peak}(A,n)^{1/n}$ over positive lengths defines `jsr A`. The sequence of roots converges to this value, including when it vanishes. `SchurWords` tests every point of the complex spectrum of each nonempty product.
* `RationalFamily.Data m d` stores the natural numerators of $m$ nonnegative matrices of order $d$, and their common denominator minus one. The recognition algorithm tests all products at each length using natural arithmetic. Recognition holds at every fixed positive size.
* Programs are mathlib's partial recursive codes. `Halts c` concerns input zero. `specialize_iff` reduces an arbitrary program and natural input to that convention. Completeness quantifies over computably enumerable predicates on the naturals and uses computable many-one reductions. For promise problems the reductions meet the promise on both branches.
* The line is $\{X_0,(1-t)X_1+tX_2\}$. A dyadic input $(a,b)$ represents $\min(a+1,2^b)/2^b$. Every positive dyadic at most one occurs. For code index $e$, the spacing is $L=2^{2(e+8)-1}$ and the parameter is $4^{-sL}$. There are $L-1$ unmarked steps between marks. The reduced numerator and denominator have combined bit length $2sL+2$.
* `Paperfolding.Factor` describes a finite sign word by an integer phase. Compatible residues at powers of two describe the full two-sided language. `Detects A F` requires a factorial language, bounded products, a uniform norm lower bound on allowed words and a bound on disjoint forbidden blocks above a norm threshold. [Sliding.lean](StrictStability/Sliding.lean) converts this last bound to a bound on all forbidden starts.

## Correspondence with the manuscript

| Result | Lean proof |
| --- | --- |
| Strict stability and recognition | [Finite contraction and exponential decay](StrictStability/Growth.lean), [limit of the roots](StrictStability/GrowthLimit.lean), [recognition](StrictStability/Recognition.lean), [halting completeness](StrictStability/Decision.lean) |
| Theorem 1.1 | [Statements](StrictStability/Statements.lean), [dyadic inputs](StrictStability/Affine.lean), [graph and decoder](StrictStability/Reduction.lean), [unconditional results](StrictStability/Main.lean) |
| Theorem 1.2 | [Fixed order](StrictStability/UniformOrder.lean), [larger orders](StrictStability/Padding.lean), [fixed sums](StrictStability/Local.lean) |
| Substochastic families and Proposition 1.3 | [Two-step test](StrictStability/Substochastic.lean), [overlap criterion](StrictStability/Overlap.lean) |
| Lemma 2.1 | [Window uniqueness](StrictStability/Paperfolding.lean), [two-sided phases](StrictStability/Dyadic.lean), [primitive recursive test](StrictStability/FactorPrimrec.lean) |
| Proposition 2.2 | [Six rows](StrictStability/SixRows.lean), [rational polynomial pair](StrictStability/RationalFolding.lean), [positive family](StrictStability/PositiveFolding.lean), [evaluation](StrictStability/PolynomialComputation.lean), [detector](StrictStability/FoldingDetector.lean) |
| Proposition 2.3 | [Graph matrices](StrictStability/GraphFamilies.lean), [graph inputs](StrictStability/GraphInput.lean), [uniform translation including empty edge sets](StrictStability/GraphSearch.lean) |
| Lemma 3.1 | [Primitive recursion](StrictStability/CounterPrimitive.lean), [finite instructions](StrictStability/CounterCompiler.lean), [universal search](StrictStability/CounterSearch.lean), [finite registers and states](StrictStability/CounterFinite.lean), [unmarked finite tables](StrictStability/QueueLemma.lean) |
| Proposition 4.1 and Lemmas 4.2–4.5 | [Synchronization](StrictStability/PhaseSync.lean), [recentering and residue coverage](StrictStability/PhaseCoverage.lean), [parity comparison](StrictStability/Phase.lean), [depths](StrictStability/PhaseDepths.lean), [two-sided directives](StrictStability/PhaseChoice.lean), [witness times](StrictStability/PhaseWitness.lean) |
| Proposition 5.1 and Lemma 6.1 | [Unmarked simulation](StrictStability/SimUnmarked.lean), [queue input](StrictStability/CounterMarked.lean), [finite graph](StrictStability/SimFinite.lean), [extraction](StrictStability/SimExtract.lean), [construction](StrictStability/SimRealize.lean), [universal marked graph](StrictStability/Simulation.lean) |
| Proposition 6.2 | [Marker estimates](StrictStability/Marker.lean), [periodic paths](StrictStability/MarkerPeriod.lean), [quadratic coefficients](StrictStability/EdgePolynomial.lean), [track limits](StrictStability/EncodedTracks.lean) |
| Lemma 6.3 | [Walsh basis](StrictStability/CodingWalsh.lean), [parameter selection](StrictStability/CodingExistence.lean), [transfer](StrictStability/CodingTransfer.lean), [uniform binary encoding](StrictStability/CodingLemma.lean) |
| Proposition 6.4 | [Uniform order](StrictStability/UniformOrder.lean), [assembly](StrictStability/Assembly.lean) |
| Lemma 6.5 | [Insertion and compression](StrictStability/Through.lean), [rational affine transfer](StrictStability/MarginTransfer.lean) |
| Section 6.6 | [Row and column sums](StrictStability/Margins.lean), [entry tolerances](StrictStability/MarginBound.lean), [main reduction](StrictStability/Local.lean) |
| Section 7.2 and Corollary 7.1 | [Length and gap in reduced bit length](StrictStability/Consequences.lean), [promises, equality and nonattainment](StrictStability/FullConsequences.lean) |
| Lemma A.1 | [Folding identity](StrictStability/FoldingIdentity.lean), [symmetric square](StrictStability/FoldingSquare.lean), [simple factors](StrictStability/SimpleFactor.lean) |
| Lemma A.2 | [510 integer checks](StrictStability/FoldingCheck.lean), [cyclic inequalities](StrictStability/Folding.lean), [local coefficients](StrictStability/FoldingJets.lean), [log spectral radius](StrictStability/FoldingRadius.lean), [analytic expansion](StrictStability/FoldingExpansion.lean) |
| Lemmas A.3 and A.4 | [Cuts](StrictStability/FoldingCuts.lean), [remainder estimates](StrictStability/FoldingRemainder.lean), [strict loss](StrictStability/FoldingLoss.lean), [forbidden starts](StrictStability/FoldingLanguage.lean), [matrix comparison](StrictStability/FoldingComparison.lean) |

The [fourth-power proof](StrictStability/FourthPower.lean) also gives a uniform power that contracts all products of bounded period at a specified threshold.

## Scope and construction choices

The proof uses a fixed finite counter program for bounded evaluation of partial recursive codes. It does not implement a parser or compiler for a particular Turing machine syntax. The graph uses four sampled marks and one coordinate per queue label. The ordinary graph theorem has both a direct matrix proof and a uniform algorithm. The algorithm searches for an impossible path length and translates this search to the fixed line.

The detector uses a rational change of basis and a fixed positive rational rescaling of the parameter. This gives the proposition on $0<\lambda\le1$, including the stated interval through $10^{-20}$. The proof does not certify the numerical bounds for the particular basis in Appendix A. Theorems about primitive recursive evaluation and translation prove existence with the fixed finite data built in. The library does not print those large tables or compute a numerical dimension threshold. The two-dimensional rational finiteness problem remains separate.

## Development

The author used OpenAI's ChatGPT and Codex to obtain the results, formalize the proofs in Lean and draft the manuscript. The author has not yet reviewed the full argument.
