# Kaplansky’s problem for Banach algebras in Lean 4

**Ilja Gogić and Bojan Kuzma**  
Equal coauthors of the Lean formalization, listed alphabetically by surname.

Suppose a complex-linear map from one unital Banach algebra onto another sends every invertible element to an invertible element. Must it preserve squares? **Yes, if it preserves the unit and the target is semisimple.** No continuity assumption on the map is needed. The source may have a nonzero radical.

This repository formalizes selected results of **Zakariae Aznay and Fadil Chabbabi**, [*Spectral isometries and invertibility preservers on Banach algebras*](https://arxiv.org/abs/2611.26462v1). Their argument connects this question to preservation of spectral radius. The Lean development also treats maps that need not preserve the unit.

Codex in ChatGPT generated the Lean code and proof adaptations. The [production and review](#production-and-review) section describes the project’s scope and how the work was checked.

## Read the statements

Start with [Challenge.lean](Challenge.lean). It gives seven statements in the namespace `Kaplansky`, using Mathlib notions directly. [Solution.lean](Solution.lean) proves them from scratch relative to its imports. The files are compiled separately. The seven deliberate `by sorry` placeholders are confined to the statement file. Neither proof module imports it. No proof depends on an admitted statement or a project-specific axiom.

In the table, A and B are complex unital associative Banach algebras with units of norm one, and T is a **surjective complex-linear map** from A to B. The algebras need not commute or have an involution. A Jordan map here means a linear map preserving squares.

| Lean declaration | Additional hypotheses and conclusions | Source or relation |
| --- | --- | --- |
| `kaplansky` | B is semisimple. If T preserves the unit and sends invertibles to invertibles, then T preserves squares. | Unital case of the forward implication in Corollary 5.4(i) |
| `spectral_isometry` | A and B are semisimple. If T preserves the unit and spectral radii, then T is bijective and preserves squares. | Theorem 1.1 |
| `spectrum_preserver` | A and B are semisimple. If the spectra of x and T(x) agree for all x, then T preserves the unit, is bijective and preserves squares. | Corollary 1.2 |
| `proposition_5_2` | B is semisimple. If T preserves the unit and the spectrum of T(x) lies in the spectrum of x for every x, then T preserves squares. Its kernel is a closed two-sided ideal, and the spectrum of T(x) equals the spectrum of the coset of x modulo this ideal. | Proposition 5.2 |
| `kaplansky_normalized` | B is semisimple and T sends invertibles to invertibles. Then u = T(1) is invertible, T is continuous, its kernel is a closed two-sided ideal containing the radical of A, and the map x ↦ u⁻¹T(x) preserves squares. | Forward part of Corollary 5.4(i) with continuity and kernel conclusions |
| `kaplansky_weighted` | Under the same assumptions, T(x²) = T(x)u⁻¹T(x). | Weighted form of the preceding identity |
| `spectral_inclusion` | B is semisimple. Unitality and the same spectral inclusion as in Proposition 5.2 imply preservation of squares. | First conclusion of Proposition 5.2 |

The last two formulations overlap other entries. Seven is the number of declarations compared. The general non-unital Jordan assertion concerns the left-normalized map. Its linearity, surjectivity and value at one follow from the corresponding facts about T and invertibility of u. The normalized declaration explicitly asserts the square identity.

## How to read the hypotheses

- `A →ₗ[ℂ] B` denotes a complex-linear map. Its type carries no boundedness hypothesis. The continuous linear equivalence used in the iteration is constructed after automatic continuity, injectivity and the bounded inverse theorem.
- `NormOneClass` expresses the paper’s standing unit-norm convention. This excludes the zero algebra. The explicit `Nontrivial` instances follow from this convention, as shown in [StatementCheck.lean](StatementCheck.lean).
- `Ring.jacobson B = ⊥` means that the Jacobson radical vanishes. The second check in that file starts with the intersection of maximal left ideals. It expands the invertibility test into a two-sided inverse and uses only the forward implication.
- The first check writes spectral radius as the real supremum of norms of complex spectral values. Attainment and the upper bound identify this with the radius used in the proof. Both checks express the square law using multiplication.
- The quotient is Mathlib’s `Ideal.Quotient.mk`. The two-sided ideal is identified pointwise with the kernel. Surjectivity is part of the input in Proposition 5.2.

## How the proof works

The source uses intermediate implications so that the spectral analysis and algebraic reduction can be checked separately. For example, `kaplansky_of_comparison` has an explicit estimate as a premise. The proof of `comparison_estimate` supplies it. The final declaration `kaplansky` has only the hypotheses of the mathematical problem.

1. The proof obtains a maximum principle for the spectral radius using powers, compactness and the Gelfand formula. An annulus argument gives the needed Liouville property. The file proves a radical criterion, automatic continuity and injectivity in the required forms.
2. In the proof of the forward perturbation bound, `boundary_ball` applies the maximum principle to a resolvent times the perturbation. This avoids an appeal to the continuity of a contour projection. The inversion-invariant circles and their shrinking perturbation radii are controlled explicitly in `Stable.invert`, `stable_next` and `forward_bounds`.
3. The relative-spectrum comparison uses a version with fixed additive slack, sufficient for the two coefficient arguments. It does not claim the sharp constants of Proposition 3.1. The proof of `support_plane` uses large scalar translates directly. `PairBound.transfer` and `PairBound.invert` handle changes of multiplication and simultaneous inversion. A decaying exponential schedule controls the accumulated loss.
4. The proof uses exact holomorphic expansions along complex lines. The cubic coefficient yields a cancellation identity that extends the backward bound from one small ball to every fixed ball. The quadratic coefficient then vanishes by the gauge estimate and semisimplicity. The proofs appear in `cubic_identity`, `LocalEst.all_balls`, `backward_of_comparison`, `squares_of_growth` and `theorem11_of_comparison`.
5. The left and right exponential twists give the kernel identities and descend to spectral isometries of the range. An algebraic proof in `DefectLaws.diagonal` replaces the final cited derivation arguments. The quotient spectrum identity follows by transporting two algebraic identities for inverses through the Jordan map.

The preprint supplies the statements and proof strategy. The changes above concern intermediate arguments. The proof does not formalize every line, all of Corollary 5.4, the general classification results, or the Fredholm applications. It gives no independent audit of every article in the bibliography.

## Reproduce the checks

Use Lean and Mathlib v4.35.0. With [Elan](https://lean-lang.org/install/), Git and Bash installed, run these commands from the repository root. Keep the included dependency lock file.

```sh
lake exe cache get
lake build
lake env bash verify.sh
```

The default build includes only Solution and StatementCheck. The script re-elaborates both in a fresh temporary directory, replays the resulting declarations with Lean’s checker relative to their imports, and tests all seven final declarations and both interface checks. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. These express propositional extensionality, classical choice and quotient soundness.

For statement comparison on Linux with working Bubblewrap, run the following separately.

```sh
lake comparator --paranoid
```

Comparator uses [comparator.json](comparator.json) to select the seven declarations. The reference file will emit the seven expected placeholder warnings. No unspecified definitions are supplied to Comparator. This check compares formal statements and checks proofs. Assessing the match with the intended mathematics also requires reading the statements.

## Production and review

Ilja Gogić and Bojan Kuzma initiated the project and specified the target statements and verification goals. Bojan Kuzma maintains the repository. The Lean implementation and proof adaptations were generated by an AI agent using the paper, Lean, Mathlib and compiler feedback. The same agent prepared the additional checks and documentation. No independent human review, endorsement by the source authors, priority claim or registry acceptance is asserted. Whether this is the earliest formalization in this generality is unknown.

An earlier [Lean development by Matthew J. Colbrook and George Stepaniants](https://github.com/MColbrook/Proof-of-the-spectral-isometry-conjecture-for-C-star-algebras/tree/e08ba6700e58aff2ba00565b83ee24b71b226ed8) addresses spectral isometries of unital C*-algebras. The present formalization uses the Banach-algebra argument of Aznay and Chabbabi. It imports no code from that earlier project. The use of a Mathlib C*-algebra module in the imports imposes no C*-algebra assumption on A or B.

The manually triggered workflow `Palomar preflight` is intended for a responsible author or maintainer after public release of the source. It checks a fixed commit using Palomar’s pipeline. It cannot register the project. A skipped job is not a pass.

## Acknowledgment

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.

## Citation and licence

For the mathematical results, cite Aznay and Chabbabi, [arXiv:2611.26462v1](https://arxiv.org/abs/2611.26462v1). For the Lean formalization, cite **Ilja Gogić and Bojan Kuzma**, *Kaplansky’s problem for Banach algebras in Lean 4*, and identify the exact revision or archived release. Both names appear in [CITATION.cff](CITATION.cff). [formalization.yaml](formalization.yaml) records the source, scope, automation and review status.

The repository’s code and documentation are offered under the [Apache License 2.0](LICENSE). Cited works and dependencies retain their own licences.
