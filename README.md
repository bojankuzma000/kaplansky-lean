# Kaplansky’s problem for Banach algebras — the solution formalized in Lean 4

**Ilja Gogić and Bojan Kuzma**

## Kaplansky’s question

In §9 of his 1970 monograph [*Algebraic and Analytic Aspects of Operator Algebras*](https://doi.org/10.1090/cbms/001), Irving Kaplansky asked under what conditions preservation of invertibility forces preservation of squares.

> Formally, let $A$ and $B$ be complex unital Banach algebras and let $T\colon A\to B$ be a unital complex-linear surjection. If $T$ sends every invertible element of $A$ to an invertible element of $B$, must $T(x^2)=T(x)^2$ hold for every $x\in A$?

**In general, the answer is no**, even for a bijection between commutative algebras. Let $A$ be the algebra of diagonal matrices in $M_4(\mathbb{C})$ and let $B=\mathbb{C} I_4+N$, where $N$ is spanned by the matrix units $E_{12},E_{13},E_{14}$. For $D\in A$ with diagonal entries $a,b,c,d$ in that order, define $T\colon A\to B$ by

```math
T(D)=
\begin{pmatrix}
a & b-a & c-a & d-a \\
0 & a & 0 & 0 \\
0 & 0 & a & 0 \\
0 & 0 & 0 & a
\end{pmatrix}.
```

The map $T$ is a unital complex-linear bijection. If $D$ is invertible, then $a\ne 0$, so its image $aI_4+R$ has inverse $a^{-1}I_4-a^{-2}R$ in $B$ because $R\in N$ and $N^2=0$. Yet $T$ sends the idempotent $E_{22}$ to $E_{12}$, so

$$T(E_{22}^2)=E_{12}\ne 0=T(E_{22})^2.$$

Here $A$ is semisimple. The Jacobson radical of $B$ contains the nonzero ideal $N$ since $N^2=0$.

Aupetit conjectured that the answer to Kaplansky’s question is affirmative when both algebras are semisimple (see [Brešar and Šemrl, Conjecture 1.1](https://doi.org/10.1016/j.exmath.2007.11.004)).

**Does semisimplicity of $B$ alone suffice?**

## The solution

In their preprint [*Spectral isometries and invertibility preservers on Banach algebras*](https://arxiv.org/abs/2611.26462v1), submitted to arXiv on 19 November 2026, **Zakariae Aznay and Fadil Chabbabi** (using OpenAI’s ChatGPT) present a proof of the Kaplansky–Aupetit conjecture without assuming that the domain is semisimple

> **Theorem (Aznay–Chabbabi, [Corollary 5.4(i)](https://arxiv.org/html/2611.26462v1#S5.Thmtheorem4), forward implication for unital maps).** Let $A$ and $B$ be complex unital Banach algebras with units of norm one, and suppose that $B$ is semisimple. Let $T\colon A\to B$ be a surjective complex-linear map satisfying $T(1_A)=1_B$. Suppose that
>
> $$x\in A^\times\quad\Longrightarrow\quad T(x)\in B^\times\qquad (x\in A).$$
>
> Then $T$ is a Jordan homomorphism, that is,
>
> $$T(x^2)=T(x)^2\qquad (x\in A).$$

(There is no loss of generality in assuming $\lVert 1_A\rVert=\lVert 1_B\rVert=1$. For nonzero algebras, the [equivalent norms described below](#how-to-read-the-hypotheses) give both units norm one without changing multiplication, invertibility or semisimplicity. If either algebra is zero, surjectivity forces $B=0$ and the conclusion is immediate.)

**We give a formal verification in Lean 4 of Aznay and Chabbabi’s proof of the theorem above.** We follow the authors’ proof strategy, adapting several intermediate arguments as explained below. Our Lean formalization does not cover the case where $\lVert 1_A\rVert>1$ or $\lVert 1_B\rVert>1$. 

Our formalization also includes their spectral isometry theorem and the related results listed in the table below. **We do not formalize the remaining claims of the preprint**, including the general classification results and the Fredholm applications.

Codex in ChatGPT generated the Lean code and proof adaptations. The [production and review](#production-and-review) section describes the project’s scope and how the work was checked.

## Read the statements

The theorem above is `Kaplansky.kaplansky` in [Solution.lean](Solution.lean). The matrix counterexample is illustrative and lies outside the Lean formalization.

Start with [Challenge.lean](Challenge.lean). It gives seven statements in the namespace `Kaplansky`, using Mathlib notions directly. [Solution.lean](Solution.lean) provides proofs of the same seven statements using its Mathlib imports, without importing `Challenge.lean`. The files are compiled separately. The seven deliberate `by sorry` placeholders are confined to `Challenge.lean`. Neither `Solution.lean` nor `StatementCheck.lean` depends on an admitted proof or a project-specific axiom.

In the table, A and B are complex unital associative Banach algebras with units of norm one, and T is a **surjective complex-linear map** from A to B. The algebras need not be commutative or carry an involution. A Jordan map here means a linear map preserving squares.

| Lean declaration | Additional hypotheses and conclusions | Source or relation |
| --- | --- | --- |
| `kaplansky` | B is semisimple. If T preserves the unit and sends invertibles to invertibles, then T preserves squares. | Unital case of the forward implication in Corollary 5.4(i) |
| `spectral_isometry` | A and B are semisimple. If T preserves the unit and spectral radii, then T is bijective and preserves squares. | [Theorem 1.1](https://arxiv.org/html/2611.26462v1#S1.Thmtheorem1) |
| `spectrum_preserver` | A and B are semisimple. If the spectra of x and T(x) agree for all x, then T preserves the unit, is bijective and preserves squares. | Corollary 1.2 |
| `proposition_5_2` | B is semisimple. If T preserves the unit and the spectrum of T(x) lies in the spectrum of x for every x, then T preserves squares. Its kernel is a closed two-sided ideal, and the spectrum of T(x) equals the spectrum of the coset of x modulo this ideal. | Proposition 5.2 |
| `kaplansky_normalized` | B is semisimple and T sends invertibles to invertibles. Then u = T(1) is invertible, T is continuous, its kernel is a closed two-sided ideal containing the radical of A, and the map x ↦ u⁻¹T(x) preserves squares. | Forward part of Corollary 5.4(i) with continuity and kernel conclusions |
| `kaplansky_weighted` | Under the same assumptions, T(x²) = T(x)u⁻¹T(x). | Weighted form of the preceding identity |
| `spectral_inclusion` | B is semisimple. Unitality and the same spectral inclusion as in Proposition 5.2 imply preservation of squares. | First conclusion of Proposition 5.2 |

The last two formulations overlap other entries. Seven is the number of declarations compared. The general non-unital Jordan assertion concerns the left-normalized map. Its linearity, surjectivity and value at one follow from the corresponding facts about T and invertibility of u. The normalized declaration explicitly asserts the square identity.

## How to read the hypotheses

- Here $A^\times$ and $B^\times$ denote the groups of invertible elements. No continuity of $T$ is assumed, and $A$ may have a nonzero radical.
- The Jordan conclusion also follows directly from [Proposition 5.2](https://arxiv.org/html/2611.26462v1#S5.Thmtheorem2). Indeed, applying the invertibility condition to $\lambda 1_A-x$ gives $\sigma_B(Tx)\subseteq\sigma_A(x)$, and taking $\lambda=0$ gives the converse.
- `A →ₗ[ℂ] B` denotes a complex-linear map. Its type carries no boundedness hypothesis. The continuous linear equivalence used in the iteration is constructed after automatic continuity, injectivity and the bounded inverse theorem.
- `NormOneClass` expresses the paper’s standing unit-norm convention. This excludes the zero algebra. The explicit `Nontrivial` instances follow from this convention, as shown in [StatementCheck.lean](StatementCheck.lean).
- For nonzero algebras the norm-one convention entails no loss of generality. On each of $A$ and $B$, use the operator norm of left multiplication $L_a(x)=ax$.<br>
  $\displaystyle \lVert a\rVert_L = \lVert L_a\rVert = \sup_{\lVert x\rVert\leq 1}\lVert ax\rVert,\qquad \frac{\lVert a\rVert}{\lVert 1\rVert}\leq \lVert a\rVert_L \leq \lVert a\rVert$.<br>
  The lower bound follows by taking $x=1/\lVert 1\rVert$ and the upper bound by submultiplicativity. Since $L_{ab}=L_aL_b$ and $L_1$ is the identity operator, this equivalent norm is submultiplicative and satisfies $\lVert 1\rVert_L=1$. The algebraic operations, invertibility, spectra and Jacobson radical are unchanged. This renorming argument lies outside the Lean formalization.
- `Ring.jacobson B = ⊥` means that the Jacobson radical vanishes. The second check in that file starts with the intersection of maximal left ideals. It expands the invertibility test into a two-sided inverse and uses only the forward implication.
- The first check writes spectral radius as the real supremum of norms of complex spectral values. Attainment and the upper bound identify this with the radius used in the proof. Both checks express the square law using multiplication.
- The quotient map is Mathlib’s `Ideal.Quotient.mk`. The two-sided ideal is identified pointwise with the kernel. Surjectivity is part of the input in Proposition 5.2.

## How the proof works

The source uses intermediate implications so that the spectral analysis and algebraic reduction can be checked separately. For example, `kaplansky_of_comparison` has an explicit estimate as a premise. The proof of `comparison_estimate` supplies it. The final declaration `kaplansky` has only the hypotheses of the mathematical problem.

1. The proof obtains a maximum principle for the spectral radius using powers, compactness and the Gelfand formula. An annulus argument gives the needed Liouville property. The file proves a radical criterion, automatic continuity and injectivity in the required forms.
2. In the proof of the forward perturbation bound, `boundary_ball` applies the maximum principle to a resolvent times the perturbation. This avoids an appeal to the continuity of a contour projection. The inversion-invariant circles and their shrinking perturbation radii are controlled explicitly in `Stable.invert`, `stable_next` and `forward_bounds`.
3. For sufficiently large $n$, `Comparison` gives the uniform bound $n|\lambda-1| < R+M+1$. It drops the dependence on the scaled initial separation $\lVert w-n(y_0-1)\rVert$ of the two orbits in (3.3). The resulting estimate is weaker than Proposition 3.1 as stated in the preprint, but sufficient for the subsequent coefficient arguments. The proof of `support_plane` uses large scalar translates directly. `PairBound.transfer` and `PairBound.invert` handle changes of multiplication and simultaneous inversion. A decaying exponential schedule controls the accumulated loss.
4. The proof uses exact holomorphic expansions along complex lines. The cubic coefficient yields a cancellation identity that extends the backward bound from one small ball to every fixed ball. The quadratic coefficient then vanishes by the gauge estimate and semisimplicity. The proofs appear in `cubic_identity`, `LocalEst.all_balls`, `backward_of_comparison`, `squares_of_growth` and `theorem11_of_comparison`.
5. The left and right exponential twists give the kernel identities and descend to spectral isometries of the range. An algebraic proof in `DefectLaws.diagonal` replaces the final cited derivation arguments. The quotient spectrum identity follows from an algebraic characterization of invertibility by two identities preserved by unital Jordan maps. An element $x$ is invertible exactly when some $y$ satisfies both $xy+yx=2\cdot 1$ and $xyx=x$.

The preprint supplies the statements and proof strategy. The changes above concern intermediate arguments. The proof does not formalize every line, all of Corollary 5.4, the general classification results, or the Fredholm applications. It gives no independent audit of every article in the bibliography.

## Reproduce the checks

Use Lean and Mathlib v4.35.0. With [Elan](https://lean-lang.org/install/), Git and Bash installed, run these commands from the repository root. Keep the included dependency lock file.

```sh
lake exe cache get
lake build
lake env bash verify.sh
```

The default build includes only Solution and StatementCheck. The script re-elaborates both modules in a fresh temporary directory and checks the axioms of all seven final declarations and both interface checks. The kernel replay checks the project declarations relative to their imports. It does not replay the entire dependency tree from an empty environment. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. These express propositional extensionality, classical choice and quotient soundness.

For statement comparison on Linux with working Bubblewrap, run the following separately.

```sh
lake comparator --paranoid
```

Comparator uses [comparator.json](comparator.json) to select the seven declarations. The reference file will emit the seven expected placeholder warnings. No unspecified definitions are supplied to Comparator. This check compares formal statements and checks proofs. Assessing the match with the intended mathematics also requires reading the statements.

## Historical background

Two classical results help explain why Kaplansky asked about squares. By the [Gleason–Kahane–Żelazko theorem](https://www.ms.uky.edu/~larry/paper.dir/karmiel.pdf#page=2), a unital linear map preserving invertibility is multiplicative if its target is commutative and semisimple. [Marcus and Purves (1959)](https://doi.org/10.4153/CJM-1959-039-4) showed that a unital linear map on $M_n(\mathbb{C})$ preserving invertibility is either multiplicative or antimultiplicative. Both possibilities give the same identity for squares.

[Russo’s example (1966)](https://doi.org/10.1090/S0002-9939-1966-0198269-4) complements the example above. His unital linear injection from $M_2(\mathbb{C})$ into $M_4(\mathbb{C})$ preserves spectra but fails to preserve squares. Here both algebras are semisimple. The missing hypothesis is surjectivity.

In two important special cases the domain could be any unital Banach algebra. [Aupetit (1979)](https://doi.org/10.2140/pjm.1979.85.11) obtained the Jordan conclusion when the target admits a separating family of finite-dimensional irreducible representations. [Mathieu and Schulz (2023)](https://doi.org/10.4064/sm230101-27-3) obtained it when the target is a $C^*$-algebra with a faithful family of tracial states.

For maps between $C^*$-algebras, [Choi, Hadwin, Nordgren, Radjavi and Rosenthal (1984)](https://doi.org/10.1016/0022-1236(84)90060-0) proved the result under the additional assumption that the map preserves the involution. For full algebras of bounded operators on Banach spaces, [Jafarian and Sourour (1986)](https://doi.org/10.1016/0022-1236(86)90073-X) treated surjections preserving spectra, and [Sourour (1996)](https://doi.org/10.1090/S0002-9947-96-01428-6) treated unital bijections preserving invertibility.

[Brešar and Šemrl (1998)](https://doi.org/10.1307/mmj/1030132294) used preservation of idempotents to settle the problem for maps from a von Neumann algebra onto a unital standard operator algebra. [Cui and Hou (2004)](https://doi.org/10.1007/s10114-004-0312-8) kept the von Neumann algebra hypothesis on the domain and allowed any semisimple Banach algebra as the target.

[Aupetit and Mouton (1994)](https://doi.org/10.4064/sm-109-1-91-100) asked whether every spectrum-preserving linear surjection between semisimple Banach algebras preserves squares. For unital linear surjections between unital $C^*$-algebras, [Mathieu and Schick (2002)](https://doi.org/10.4064/sm152-2-6) conjectured that preserving the spectral radius alone suffices. [Colbrook and Stepaniants (2026)](https://arxiv.org/abs/2610.40470) presented a proof of this conjecture.

The proof formalized here uses an idea that Aznay and Chabbabi trace to [Harris (2004, Theorem 6)](https://www.ms.uky.edu/~larry/paper.dir/karmiel.pdf#page=6). To compare two multiplications on the same Banach space, one composes the two inversion maps. Aznay and Chabbabi study this composition by estimating the relative spectra of pairs of iterates.

## Production and review

Ilja Gogić and Bojan Kuzma initiated the project and specified the target statements and verification goals. Bojan Kuzma maintains the repository. The Lean implementation and proof adaptations were generated by an AI agent using the paper, Lean, Mathlib and compiler feedback. The same agent prepared the additional checks and documentation. No independent human review, endorsement by the source authors, priority claim or registry acceptance is asserted. Whether this is the earliest formalization in this generality is unknown.

An earlier [Lean development by Matthew J. Colbrook and George Stepaniants](https://github.com/MColbrook/Proof-of-the-spectral-isometry-conjecture-for-C-star-algebras/tree/e08ba6700e58aff2ba00565b83ee24b71b226ed8) addresses spectral isometries of unital C*-algebras. The present formalization uses the Banach-algebra argument of Aznay and Chabbabi. It imports no code from that earlier project. The use of a Mathlib C*-algebra module in the imports imposes no C*-algebra assumption on A or B.


## Acknowledgment

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.

## Citation and licence

For the mathematical results, cite Aznay and Chabbabi, [arXiv:2611.26462v1](https://arxiv.org/abs/2611.26462v1). For the Lean formalization, cite **Ilja Gogić and Bojan Kuzma**, *Kaplansky’s problem for Banach algebras in Lean 4*, and identify the exact revision or archived release. Both names appear in [CITATION.cff](CITATION.cff). [formalization.yaml](formalization.yaml) records the source, scope, automation and review status.

The repository’s code and documentation are offered under the [Apache License 2.0](LICENSE). Cited works and dependencies retain their own licences.
