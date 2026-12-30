# Vigneaux in Lean · R21

**Target** — Juan Pablo Vigneaux, [*Information structures and their cohomology*, v4](https://arxiv.org/abs/1709.07807v4), Theorem 1.3.2 at α = 1. [42 proof cards](proof-queue.tsv) have IDs V.01–42. V.01–13 and V.17–18 are checked. See the [contexts audit](AuditContexts.lean). The classification is open. The target covers the Shannon part of the paper. A general α, the quantum examples and a complete inventory of every section remain separate work.

## A reading route

1. Start on [p. 10](https://arxiv.org/pdf/1709.07807v4#page=10) with (17). Read through p. 11. Then go back to [Definition 1.2.1, p. 6](https://arxiv.org/pdf/1709.07807v4#page=6). Arrows mean refinement. An object is a reading with its possible outputs. Compatible readings have a joint reading. A pair of outputs may be impossible. A finite structure has finite outcome sets, even if there are infinitely many objects.
2. Read [pp. 28–30](https://arxiv.org/pdf/1709.07807v4#page=28), especially (42). For α = 1, acting on a functional by X means averaging its value under the conditional laws given the observed values of X. Zero-mass events contribute nothing. The law stays on the original carrier.
3. Return to (17). The equation for a natural family of functionals is

   $$0 = X\cdot f[Y] - f[XY] + f[X].$$

   For entropy, this reads $H(Y\mid X)-H(X,Y)+H(X)=0$. For a fair bit observed twice the three terms are 0, −log 2 and log 2. For two independent fair bits they are log 2, −2 log 2 and log 2. The [R02 calculation](../../lean/Ste/Operational/Literature/R02/Conditioning.lean) proves the identity for partitions of one finite positive law. In Lean the joint partition is the meet because the order is refinement.
4. Read [§4.4, p. 35](https://arxiv.org/pdf/1709.07807v4#page=35). Naturality at the terminal object forces degree-zero cochains to be constant. The averaging action fixes constants. Thus degree-one boundaries vanish at α = 1. A nonzero entropy cocycle then gives a nonzero class.
5. Read [§4.6, pp. 42–43](https://arxiv.org/pdf/1709.07807v4#page=42) for the converse. Trace the local input to Proposition 4.5.7, Definition 4.5.6 and Theorem 4.5.4. The comparison source is Baudot and Bennequin, [p. 3270, equations (29)–(30)](https://mdpi-res.com/d_attachment/entropy/entropy-17-03253/article_deploy/entropy-17-03253.pdf#page=18). Equation (29) makes locality explicit.

**Companion reading for V.22–23.** Vigneaux cites [Csiszár’s 2008 survey](https://www.mdpi.com/1099-4300/10/3/261) on p. 2. Compare [R37, p. 263](../../sources/operational-knowledge/csiszar2008axiomatic/original.pdf#page=3) with R21, equations (60)–(61). Track when the two functions agree and which symmetry is justified before changing arguments. R37 reference 36 identifies [Kannappan and Ng (1973)](https://doi.org/10.1090/S0002-9939-1973-0312110-1). The original analytic proof still needs verification.

## What the classification would buy us

Under the source hypotheses, the Shannon degree-one cohomology is a real parameter for each connected component of the subcategory of observables with more than one outcome. The theorem concerns families of functionals varying with the law. It would constrain the possible ways to price compatible information, given precisely that conditioning action and regularity. It does not specify what an agent can achieve.

Take care with the hypotheses. The probability functor is adapted, all marginalizations are surjective, and each nontrivial observable has a refinement that is a nondegenerate product in the technical sense of Definition 4.5.6. Positivity of one table cannot substitute for these conditions. V.27 checks boundary indexing in the lattice path. V.33 asks whether each relevant marginal admits a law with nonzero entropy so that equality of multiples detects equality of scalars. If an extra assumption is needed, preserve the distinction in the statement ledger.

## Proof releases

| Cards | Owner of the next step | Release criterion |
|---|---|---|
| V.01–05 | Sol | Finite mass, pushforward, positive conditioning and the α = 1 action on constants checked. [Marginal maps](../../lean/Ste/Operational/Literature/R21/Marginal.lean) compose and commute with positive conditioning. |
| V.06–09 | Terra | [Conditional meets and the Shannon instance](../../lean/Ste/Operational/Literature/R21/Structure.lean), [adapted families and full-simplex surjectivity](../../lean/Ste/Operational/Literature/R21/Adapted.lean) checked. |
| V.10–16 | Luna and Terra | [Composition and pullback](../../lean/Ste/Operational/Literature/R21/Action.lean) are checked. [Measurable conditioning and action](../../lean/Ste/Operational/Literature/R21/Measurable.lean) are checked. Construct the natural low-degree complex and prove the zero-boundary result. |
| V.17–21 | Sol and Luna | [Entropy on the full simplex](../../lean/Ste/Operational/Literature/R21/Entropy.lean) agrees with R02 on the positive support. The finite chain rule includes zero fibers. Next construct a natural cochain and evaluate its class. |
| V.22–25 | Terra | Reduce the two-function equation, retrieve Kannappan and Ng (1973), and prove the analytic uniqueness input. V.24 needs subcards from that proof. A conditional version cannot close V.24. |
| V.26–31 | Sol and Luna | Formalize nondegenerate products and prove local proportionality by path induction. |
| V.32–36 | Sol and Luna | Descend along surjective marginals, compare scales along zigzags, construct the linear equivalence and review hypotheses. |
| V.37–40 | Luna | Build the bar resolution and prove the comparison to derived functors. This is an additional gate for a derived-functor claim. |
| V.41–42 | Terra | Compare the conditioning complex with [task incidence](OperatorData.md) on the smallest useful tables. Seek an explicit map or a specific failed naturality square. |

**Audit boundary.** The finite structure can have infinitely many objects. The Shannon instance uses a nonempty finite world set. Adapted families require closure under marginalization and positive conditioning. Surjectivity is proved for the full simplex and remains a separate assumption for other families. V.03 checks the unrestricted pointwise average on the full simplex. V.10–11 extend this to adapted families and prove the action agrees with successive conditioning under the injective product relabeling. See the [action audit](AuditOperators2.lean). V.12–13 use the sigma algebra induced by weight coordinates on finite laws. Conditioning is measurable on the positive-event subtype and the action preserves measurability with a separate zero branch. Linear module packaging, the cochain differential and all classification claims are still open. [Audit](AuditR21.lean) · [Types and axioms](declarations-R21.txt) · [Source ledger](source-claims.tsv).
