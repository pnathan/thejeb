# Conditional expectation, maximal correlation and common information

**First pass: 2026-12-30.** Two versioned, freely available primary papers provide the strongest direct match found for the finite-law information work. Their private PDFs and hashes are recorded in the R47/R48 source manifests. The key comparison is not “entropy equals an operator norm”: entropy budgets and maximal correlation measure different things. R47 supplies the conditional-expectation/operator bridge; R48 constrains an information budget by that dependence measure.

[Decision sufficiency](DecisionSufficiency.md) gives the quantitative bound and the exact test for a finite menu. [Quantitative reading](QuantitativeReading.md) covers R49–50.

## What Lean establishes

Let $P,Q$ be readings of one finite world set with strictly positive weights. Write $C=P\sqcup Q$ for their greatest common abstraction in the project's refinement order. A payoff $f$ assigns a real number to each $Q$ outcome. Compare two ways to predict it after observing $P=a$.

* `predict` takes the conditional expectation given $a$, using the joint masses.
* `predictCommon` retains only the component $C(a)$, averaging over all $Q$ outcomes in that component with their marginal weights.

[Prediction.lean](../../lean/Ste/Operational/Literature/R47/Prediction.lean) proves that the first map preserves constants. Reversing the two readings gives its adjoint for the probability-weighted pairings. It also proves the following three tests equivalent to **equality of the two linear maps on every payoff**.

1. Conditional mutual information given $C$ is zero.
2. Every compatible pair of outcomes is occupied and the real incidence class of the log masses vanishes.
3. The Shannon inequality is tight, $H(P)+H(Q)=H(P\sqcap Q)+H(C)$.

Testing indicators of single $Q$ outcomes recovers the whole conditional distribution. This explains why knowing the common label suffices even when $P$ and $Q$ each contain additional distinctions. For example, if a payoff depends only on $Q$, observing the extra part of $P$ cannot change its conditional mean in this equality case. Requiring accuracy for just one payoff is weaker.

[Audit and axioms](declarations-Prediction.txt) · [Dependency graph](../../tools/theorems/README.md). The result uses the finite incidence complex. The Vigneaux classification, the operator norm and the singular-value theorem below remain open here.

## R47 — Lei Yu, “On Conditional Correlations”

arXiv:1811.03918v2, 20 pp. Theorem 2, Eq. (4), PDF pp. 3–4, writes conditional maximal correlation as

\[
\rho_m(X;Y\mid U)=\sup_f\sqrt{\frac{\mathbb E[\operatorname{Var}(\mathbb E[f(X,U)\mid Y,U]\mid U)]}{\mathbb E[\operatorname{Var}(f(X,U)\mid U)]}}.
\]

The optimization is over measurable functions with finite conditional variance and a nonzero denominator. This is the norm of the conditional-expectation map after centering within each U stratum. The paper does not develop abstract Hilbert-space projection formalism; that operator interpretation is the functional-analysis translation of its variance formula.

For finite discrete X,Y, Theorem 4 (PDF p. 6) identifies \(\rho_m(X;Y\mid U)\) with the essential supremum of the stratumwise second singular value of the normalized joint matrix
\(Q_u(x,y)=P(x,y\mid u)/\sqrt{P(x\mid u)P(y\mid u)}\). Theorem 5 (PDF p. 7) gives \(\rho_m=0\) iff X and Y are conditionally independent given U; for finite alphabets, \(\rho_m=1\) iff there is positive conditional Gács–Körner common information. Theorem 7 (PDF p. 8) gives tensorization as the maximum of component coefficients when coordinate pairs are conditionally independent given U. Its unconditional tensorization result is attributed to H. S. Witsenhausen, “On sequences of pairs of dependent random variables,” *SIAM J. Appl. Math.* 28(1), 100–113 (1975); its unconditional singular-value result is attributed to Rényi. These references are useful leads, but the current proof notes rely on Yu’s checked conditional statements.

**Mechanization recommendation.** Start with a finite carrier and probability mass function; restrict all functions to the positive support so the L² denominator and `Q_u` entries are defined. Define conditional expectation as the finite weighted averaging operator for a map/partition. Prove preservation of constants, idempotence and self-adjointness in the weighted inner product. Then prove its centered norm is zero iff each positive-mass stratum factorizes. A finite matrix identity can follow once a singular-value or operator-norm API is chosen. Leave the essential supremum and general tensorization until the finite version is stable. The source’s theorem does not cover zero-mass strata by a defined `Q_u`; they are ignored by the essential supremum. The value-one criterion offers a particularly concrete STE bridge: on each finite bipartite support graph conditioned on a positive-mass value of U, positive conditional Gács–Körner common information is the entropy of the connected-component label (R19), so \(\rho_m(X;Y\mid U)=1\) exactly when some such stratum has more than one positive-mass component. This is a finite support-connectivity test against the singular-value calculation.

R47 also introduces an information-correlation function \(C_\beta(X;Y)\) (Definition 6, PDF p. 11): minimize \(I(X,Y;W)\) over kernels with \(\rho_m(X;Y\mid W)\leq\beta\). Proposition 1 (PDF p. 12) gives \(|W|\leq|X||Y|\) for finite support, monotonicity, Wyner and Gács–Körner endpoint values, and additivity across i.i.d. pairs. This is a precise “information generates and bounds” bridge: the auxiliary variable generates a reduction in conditional dependence, while its mutual-information cost is controlled by the selected correlation threshold. It is a useful finite target once the conditional operator is defined.

## R48 — Lei Yu, Houqiang Li & Chang Wen Chen, “Generalized Common Informations”

arXiv:1610.09289v3, 45 pp. Definitions 8–9 and Lemma 15 (PDF pp. 16–17) define the same one-shot dependence-constrained \(C_\beta(X;Y)=\inf I(XY;U)\) and an asymptotic exact counterpart \(K_\beta\). For finite alphabets the auxiliary variable in the infimum can be bounded by \(|X||Y|+1\); both quantities decrease with \(\beta\). The endpoint statements identify \(C_0\) with Wyner common information and the left limit at 1 with Gács–Körner common information. R19 already contains the connected-component/deterministic-common-statistic side of this comparison. The main extraction and synthesis theorems in §§V–VI are asymptotic operational results, beyond a first finite Lean pass.

**Mechanization recommendation.** First use the built finite entropy chain APIs—`STE.Operational.R21.Law.finite_chain`, `finite_reading_chain`, and the zero-inclusive `entropy_on_support`—to express \(I(XY;U)=H(XY)-H(XY\mid U)\) for a finite auxiliary law. Treat the admissibility predicate \(\rho_m(X;Y\mid U)\leq\beta\) as a separate operator layer. A finite optimization with a fixed alphabet bound is a later task; do not claim the asymptotic rates from a one-shot finite proof. At \(\beta\uparrow1\), test a support with multiple connected components against R19's common label; at \(\beta=0\), distinguish conditional independence from deterministic common information.

## Reading map

| Source | Passage | Useful relation | Lean priority |
|---|---|---|---|
| R47 | Theorem 2, Eq. (4), PDF 3–4 | conditional expectation / variance explained | finite weighted averaging and centered L² norm |
| R47 | Theorems 4–5, PDF 6–7 | singular-value matrix; zero norm iff conditional independence | factorization on positive support, then matrix operator norm |
| R47 | Theorem 7, PDF 8 | conditional tensorization | defer until finite operator API |
| R47 | Definition 6, Proposition 1, PDF 11–12 | information cost under a correlation constraint | finite auxiliary support; chain-rule reduction |
| R48 | Defs. 8–9, Lemma 15, PDF 16–17 | common information under maximal-correlation budget | finite entropy chain first; rate results deferred |

Independent review remains pending. These sources motivate operator and information-budget extensions; they do not assert that STE's H¹ obstruction is maximal correlation or a common-information rate.
