# Vigneaux in Lean · R21

**Target** — Juan Pablo Vigneaux, [*Information structures and their cohomology*, v4](https://arxiv.org/abs/1709.07807v4), Theorem 1.3.2 at α = 1. [42 proof cards](proof-queue.tsv) have IDs V.01–42. V.01–22, V.26, V.28 and V.41 are checked. See the [low-degree audit](AuditLowDegree.lean) and [declarations](declarations-LowDegree.txt). The classification is open. The target covers the Shannon part of the paper. A general α, the quantum examples and a complete inventory of every section remain separate work.

## A reading route

1. Start on [p. 10](https://arxiv.org/pdf/1709.07807v4#page=10) with (17). Read through p. 11. Then go back to [Definition 1.2.1, p. 6](https://arxiv.org/pdf/1709.07807v4#page=6). Arrows mean refinement. An object is a reading with its possible outputs. Compatible readings have a joint reading. A pair of outputs may be impossible. A finite structure has finite outcome sets, even if there are infinitely many objects.
2. Read [pp. 28–30](https://arxiv.org/pdf/1709.07807v4#page=28), especially (42). For α = 1, acting on a functional by X means averaging its value under the conditional laws given the observed values of X. Zero-mass events contribute nothing. The law stays on the original carrier.
3. Return to (17). The equation for a natural family of functionals is

   $$0 = X\cdot f[Y] - f[XY] + f[X].$$

   For entropy, this reads $H(Y\mid X)-H(X,Y)+H(X)=0$. For a fair bit observed twice the three terms are 0, −log 2 and log 2. For two independent fair bits they are log 2, −2 log 2 and log 2. The [R02 calculation](../../lean/Ste/Operational/Literature/R02/Conditioning.lean) proves the identity for partitions of one finite positive law. In Lean the joint partition is the meet because the order is refinement.
4. Read [§4.4, p. 35](https://arxiv.org/pdf/1709.07807v4#page=35). Naturality at the terminal object forces degree-zero cochains to be constant. The averaging action fixes constants. Thus degree-one boundaries vanish at α = 1. A nonzero entropy cocycle then gives a nonzero class.
5. Read [§4.6, pp. 42–43](https://arxiv.org/pdf/1709.07807v4#page=42) for the converse. Trace the local input to Proposition 4.5.7, Definition 4.5.6 and Theorem 4.5.4. The comparison source is Baudot and Bennequin, [p. 3270, equations (29)–(30)](https://mdpi-res.com/d_attachment/entropy/entropy-17-03253/article_deploy/entropy-17-03253.pdf#page=18). Equation (29) makes locality explicit.

**Companion reading for V.22–23.** Vigneaux cites [Csiszár’s 2008 survey](https://www.mdpi.com/1099-4300/10/3/261) on p. 2. Compare [R37, p. 263](../../sources/operational-knowledge/csiszar2008axiomatic/original.pdf#page=3) with R21, equations (60)–(61). Track when the two functions agree and which symmetry is justified before changing arguments. R37 reference 36 identifies [Kannappan and Ng (1973)](https://doi.org/10.1090/S0002-9939-1973-0312110-1). The original analytic proof still needs verification.

## What Lean now distinguishes

In the [low-degree complex](../../lean/Ste/Operational/Literature/R21/Complex.lean), a cochain is a measurable family. Restricting the law first or moving the observation to a finer base gives the same evaluation. For compatible observations the bar differentials satisfy $d^1d^0=0$. At $α=1$ terminality forces each natural zero-cochain to be constant on each law space, so $d^0$ vanishes.

[Shannon entropy](../../lean/Ste/Operational/Literature/R21/EntropyCochain.lean) is a cocycle on these families. The product reading embeds in the pair of outcome sets. Its image need not contain every pair. Injective relabeling preserves entropy, and the conditioning term agrees with the Shannon partition calculation in T101. The quotient identifies cocycles whose difference is a boundary. A [fair binary law](../../lean/Ste/Operational/Literature/R21/ComplexTest.lean) gives an evaluation of $\log 2$, while every boundary evaluates to zero. Consequently the entropy class in this quotient is nonzero whenever such a law occurs.

[Proposition 4.5.1](../../lean/Ste/Operational/Literature/R21/Rigidity.lean) gives a complementary test. For **any** cocycle, repeating a reading forces its self-conditioning term to vanish. At a point mass the conditional law stays fixed. The evaluation therefore vanishes at each point mass **in the adapted family**, and on every singleton carrier. A family may omit some point masses.

## Evaluating a class on a Shannon square

[V.41](../../lean/Ste/Operational/Literature/R21/Comparison.lean) uses all Shannon partitions on a nonempty finite set and the full simplex on each quotient. A degree-one class $z$ has well-defined real evaluations $e_μ(P,z)$ at the pushforward of a positive law $μ$ along the reading $P$. On the incidence side the real degree-one coefficients are functions on occupied edges modulo vertex differences. The comparison goes through a scalar depending on the chosen law.

$$D_μ(z)=e_μ(P,z)+e_μ(Q,z)-e_μ(P\sqcap Q,z)-e_μ(P\sqcup Q,z).$$

For the Shannon class, this equals conditional mutual information given the common deterministic reading. Zero is equivalent both to sufficiency for every finite action menu and to full compatible support with zero log-mass class. On the same four-world binary square, the class is nonzero, its defect is zero at the uniform law and positive at a correlated law. No fixed function of the class alone can return the corresponding log-mass class for every law. V.42 still needs the naturality comparison.

## Path conventions

[Path.lean](../../lean/Ste/Operational/Literature/R21/Path.lean) proves that the last edge of a complete northeast path cannot have both successor coordinates available. Definition 4.5.6(1), pp. 39–40, asks for the transverse successor on precisely such an edge. For instance a final east step already lies on the last row. The interior encoding uses the Y bound in both vertical patterns where the second printed bound uses X. It also distinguishes three witnesses from three distinct witnesses. V.26 is checked. V.27 stays open pending a justified convention for the boundary steps. No correction to the full theorem is assumed.

## The analytic step

[The binary reduction](../../lean/Ste/Operational/Literature/R21/Binary.lean) takes equation (60) at $α=1$ on $x,y>0$ with $x+y≤1$. At $x+y=1$, endpoint vanishing gives $v(t)=u(1-t)$. It does not yet give $u(t)=u(1-t)$. Substitution yields equation (61) and the separate zero-coordinate cases extend it to $0≤x,y<1$ with $x+y≤1$. The two corners with zero denominators are excluded.

V.23 needs Pl. Kannappan and C. T. Ng, [*Measurable solutions of functional equations related to information theory*](https://doi.org/10.1090/S0002-9939-1973-0312110-1), Proc. Amer. Math. Soc. 38 (1973), 303–310. Crossref confirmed the bibliographic record. On 2026-12-30 the AMS PDF returned HTTP 403, and the repository and archive searches found no accessible copy. The original domain, regularity hypotheses and endpoint conventions remain unverified. The [R53 analysis](AnalyticReading.md) matches equation (61) to a published theorem and records the remaining local boundedness dependency. No measurable uniqueness result has been imported as an axiom.

## What the classification would buy us

Under the source hypotheses, the Shannon degree-one cohomology is a real parameter for each connected component of the subcategory of observables with more than one outcome. The theorem concerns families of functionals varying with the law. It would constrain the possible ways to price compatible information, given precisely that conditioning action and regularity. It does not specify what an agent can achieve.

Take care with the hypotheses. The probability functor is adapted, all marginalizations are surjective, and each nontrivial observable has a refinement that is a nondegenerate product in the technical sense of Definition 4.5.6. Positivity of one table cannot substitute for these conditions. V.27 checks boundary indexing in the lattice path. V.33 asks whether each relevant marginal admits a law with nonzero entropy so that equality of multiples detects equality of scalars. If an extra assumption is needed, preserve the distinction in the statement ledger.

## Proof releases

| Cards | Owner of the next step | Release criterion |
|---|---|---|
| V.01–05 | Sol | Finite mass, pushforward, positive conditioning and the α = 1 action on constants checked. [Marginal maps](../../lean/Ste/Operational/Literature/R21/Marginal.lean) compose and commute with positive conditioning. |
| V.06–09 | Terra | [Conditional meets and the Shannon instance](../../lean/Ste/Operational/Literature/R21/Structure.lean), [adapted families and full-simplex surjectivity](../../lean/Ste/Operational/Literature/R21/Adapted.lean) checked. |
| V.10–16 | Luna and Terra | [Composition and pullback](../../lean/Ste/Operational/Literature/R21/Action.lean) are checked. [Measurable conditioning and action](../../lean/Ste/Operational/Literature/R21/Measurable.lean) are checked. Natural cochains, the two differentials and vanishing of degree-one boundaries are checked. |
| V.17–21 | Sol and Luna | [Entropy on the full simplex](../../lean/Ste/Operational/Literature/R21/Entropy.lean) agrees with R02 on the positive support. The finite chain rule includes zero fibers. The class and fair binary witness are checked. |
| V.22–25 | Terra | V.22 reduces the two-function equation. Obtain Kannappan and Ng (1973) and prove the analytic uniqueness input. V.24 needs subcards from that proof. A conditional version cannot close V.24. |
| V.26–31 | Sol and Luna | V.28 checks point masses and singleton outcomes. V.26 checks the path geometry. Resolve V.27 before local proportionality by induction. |
| V.32–36 | Sol and Luna | Descend along surjective marginals, compare scales along zigzags, construct the linear equivalence and review hypotheses. |
| V.37–40 | Luna | Build the bar resolution and prove the comparison to derived functors. This is an additional gate for a derived-functor claim. |
| V.41–42 | Terra | V.41 evaluates a class on the full binary table. V.42 asks for a naturality test under restriction and reversible recoding. |

**Audit boundary.** The finite structure can have infinitely many objects. The Shannon instance uses a nonempty finite world set. Adapted families require closure under marginalization and positive conditioning. Surjectivity is proved for the full simplex and remains a separate assumption for other families. V.03 checks the unrestricted pointwise average on the full simplex. V.10–11 extend this to adapted families and prove the action agrees with successive conditioning under the injective product relabeling. See the [action audit](AuditOperators2.lean). V.12–13 use the sigma algebra induced by weight coordinates on finite laws. Conditioning is measurable on the positive-event subtype and the action preserves measurability with a separate zero branch. The low-degree quotient has a zero class. Its linear space structure, the full bar resolution and classification remain open. [Audit](AuditR21.lean) · [Types and axioms](declarations-R21.txt) · [Source ledger](source-claims.tsv).
