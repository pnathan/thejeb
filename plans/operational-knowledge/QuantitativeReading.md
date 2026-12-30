# Relative entropy, value of information and bounded-loss prediction

**First pass: 2026-12-30.** R49 and R50 are independent primary papers with different scopes. R49 (Reid & Williamson, JMLR 12 (2011), 731–817) develops an exact risk/divergence correspondence for binary experiments and generalized Pinsker bounds. R50 (Xu & Raginsky, NIPS 2017, arXiv:1705.07809v2) bounds an expected generalization gap by mutual information. The local PDFs are private working copies in their manifests. No claim below says that an expected generalization bound is a pointwise regret guarantee.

## R49 · Information, divergence and decision risk

In §4.6, Theorem 8 (printed p. 750, PDF p. 20), a proper loss with Bayes risk $L$ gives statistical information
$$
\Delta L=L(\pi,M)-L(\eta,M)
$$
which the authors identify with the Bregman information of the posterior $\eta(X)$. This is the risk removed by observing X rather than using only the prior $\pi$. Theorem 9 (same page) relates the statistical information in a binary experiment with class-conditional distributions $P,Q$ to an $f$-divergence. The text identifies log loss with KL, square loss with triangular discrimination, and 0–1 loss with variational divergence. For finite variables under log loss, the value of the observation is $I(Y;X)=D(P_{XY}\Vert P_XP_Y)$. Theorem 25 (printed p. 768, PDF p. 38) gives a tight pointwise proper-surrogate regret lower bound from a fixed cost-weighted classification regret. This theorem is not a bounded-loss assumption; the log score is unbounded at probabilities 0 and 1.

The authors use $V(P,Q)=2\sup_A|P(A)-Q(A)|=\lVert P-Q\rVert_1$, twice the usual TV distance. Appendix E (printed p. 794, PDF p. 64) states Pinsker as $D(P\Vert Q)\geq V(P,Q)^2/2$. Theorem 31 and Corollary 32 (printed pp. 770–771, PDF pp. 40–41) give sharper best-possible lower bounds in this convention. The project proves its scalar estimate independently. We have no attribution of that scalar estimate to these passages.

### Finite bounded-loss value of side information (derived corollary)

Let X,Y and action set A be finite, let $0\leq\ell(y,a)\leq B$, and define the value of observing X by
$$
\mathrm{VoI}=\min_{a\in A}\mathbb E\ell(Y,a)-\mathbb E_X\min_{a\in A}\mathbb E[\ell(Y,a)\mid X].
$$
At each x, compare the same conditionally optimal action under the marginal and conditional laws. This bounds the marginal minimum minus the conditional minimum from above by $B\,\mathrm{TV}(P_{Y\mid X=x},P_Y)$. Pinsker and Jensen then yield
$$
0\leq\mathrm{VoI}\leq B\sqrt{I(X;Y)/2}.
$$
Here $I(X;Y)=\mathbb E_X D(P_{Y\mid X}\Vert P_Y)$, and $D(P_{Y\mid x}\Vert P_Y)$ is finite for each positive-mass x in a finite model. This is a derived implication of Pinsker plus bounded loss, not a theorem quoted from R49. It is directly testable against finite common-statistic and policy examples.

## R50 · Mutual information and expected generalization

Lemma 1 and Theorem 1 (PDF pp. 3–4) consider a randomized learner $P_{W\mid S}$ with training sample $S\sim\mu^n$. If every loss $\ell(w,Z)$ is $\sigma$-sub-Gaussian under $\mu$, then the expected population-minus-empirical gap satisfies
$$
\mathrm{gen}(\mu,P_{W\mid S})\leq \sqrt{2\sigma^2 I(S;W)/n}.
$$
If $\ell\in[a,b]$, Hoeffding’s lemma gives $\sigma=(b-a)/2$, hence
$$
\mathrm{gen}\leq(b-a)\sqrt{I(S;W)/(2n)}.
$$
The stated theorem is an expectation bound in one direction; it does not by itself bound $|L_\mu(W)-L_S(W)|$ or the per-example regret. Their Theorem 2 replaces $I(S;W)$ by mutual information between the output and the collection of empirical risks, which can be smaller.

## Mechanization assessment

[The checked comparison](DecisionSufficiency.md) conditions on the common label. For a finite law with strictly positive world masses, the entropy defect is the conditional information. A missing pair can have zero joint mass and positive reference mass. The proof keeps such pairs in the sum.

[Scalar.lean](../../lean/Ste/Operational/Literature/R47/Scalar.lean) proves
$3(u-v)^2\le 2(u+2v)L(u,v)$ for nonnegative masses with $u>0$ implying $v>0$, where $L(u,v)=u\log(u/v)+v-u$ when $u>0$ and $L(0,v)=v$. Normalization and the identity $(t+2)^3-27t=(t-1)^2(t+8)$ give the derivative bound. In [Stability.lean](../../lean/Ste/Operational/Literature/R47/Stability.lean), Cauchy–Schwarz then yields Pinsker on each row. [Value.lean](../../lean/Ste/Operational/Literature/R47/Value.lean) proves the expected gain bound for unit-range rewards. The general loss formula above uses a rescaling and the special case of a constant common label. Its exact minimum-over-actions formulation has no separate audit entry.

The next comparison for stronger constants is R49 Theorem 31, with its variational parameter and support conditions. R50 would first require an i.i.d. product law and the sub-Gaussian estimate. [R51](DecisionSufficiency.md#4-why-the-order-on-noisy-readings-matters) addresses the independent question of how many actions are needed to distinguish two information sources.

| Source passage | Main claim | Hypotheses / boundary | Suggested formal target |
|---|---|---|---|
| R49 Theorems 8–9, printed p. 750 / PDF p. 20 | value of information as Bregman information and an f-divergence | proper loss for Thm. 8; binary experiment for Thm. 9 | log-loss specialization to finite mutual information |
| R49 Theorem 25, printed p. 768 / PDF p. 38 | cost-regret controls proper surrogate regret | pointwise regret; no bounded-loss hypothesis | finite binary action/regret instance |
| R49 Appendix E, p. 794 / PDF p. 64 | KL ≥ V²/2 with V=2TV | relative entropy orientation and TV convention | finite Pinsker with explicit normalization |
| R50 Theorem 1, PDF p. 4 | expected generalization gap bounded by $I(S;W)$ | i.i.d. sample; sub-Gaussian losses; one-sided expectation | finite bounded-loss specialization |

Independent review is pending. The finite policy bound is a project comparison. The stronger source results have separate hypotheses and remain open here.
