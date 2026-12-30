# What survives an observation?

**Reading note R39 · STE and Shannon**

Daniel Lazarev, [*A Structural Characterization of Entropy Functionals*](https://arxiv.org/abs/2608.13917v1), 14 August 2026, 31 pages. Page numbers refer to v1. [Original](https://arxiv.org/pdf/2608.13917v1) · [52-reference audit](Lazarev-references.tsv) · [Lean checks](../../lean/Ste/Operational/Literature/R39/Checks.lean)

**Recommendation.** Take Proposition 3.3 into the finite information lattice first. It gives an exact answer to a sharply bounded question. Which distinctions can an observer discard while preserving the evidence for one law against another? The answer depends on the pair of laws. STE can independently ask which distinctions a particular action needs. The two tests can disagree in either direction.

The strongest contribution I see is the route from a maximum at a reference measure to harmonic-mean comparison, and from there to a statistical equality test. Remark 5.2 makes this particularly useful for Shannon's lattice. Replace each cell's density by its reference-weighted average. Each refinement tightens the resulting entropy bound. Alongside this numerical bound we can track exactly when a task first becomes doable.

## 1. A four-world test

Let a world consist of an operator bit $t$ and a datum bit $x$. Under $Q$ each of the four worlds has mass $1/4$. Under $P$ each world with $t=0$ has mass $1/8$ and each with $t=1$ has mass $3/8$. Under either law $x$ is a fair bit independent of $t$. Observe only $t$.

* **Shannon loss.** The projection forgets one bit. In the units of [Baez, Fritz and Leinster, Theorem 2](https://doi.org/10.3390/e13111945) with unit multiplier and natural logs the loss is $\log 2$. This calculation follows by conditioning on $t$.
* **Evidence.** The ratio $P/Q$ equals $1/2$ or $3/2$ according to $t$. It survives exactly. For every real function $F$, the sum $\sum Q F(P/Q)$ is unchanged by projection. Both sums equal $[F(1/2)+F(3/2)]/2$.
* **Action.** Reporting $t$ is safe on each observed cell. Reporting $x$ fails on both cells. Switching to observation $x$ solves that second task and loses the ratio.

The [Lean audit](declarations-R39.txt) checks ratio recovery, the identity for arbitrary $F$, and the two action tests in the existing finite-law and sufficiency interfaces. The one-bit entropy calculation is by hand. These checks use four positive masses, so no impossible world or exceptional null set accounts for the disagreement.

**What this says about local knowledge.** In Shannon's refinement order, the two projections are incomparable. In one task a whole ratio cell is usable. In the other the same cell contains a conflict. Thus the choice of operator and admissible answers matters even when the laws and information budget have already been fixed.

**A local obstruction to try next.** Put three equiprobable worlds in one ratio fiber, with safe menus $\{a,b\}$, $\{b,c\}$ and $\{c,a\}$. Any two worlds admit a common action. The three together admit none. The complex of jointly manageable subsets is the boundary of a triangle. Its three edges carry different forced actions, so their choices disagree on the overlaps. A pair and a singleton suffice as a partition. The predicted minimum extra cost in this fiber is the binary entropy of $1/3$, about $0.918$ bits. The stricter-than-zero and cheaper-than-full inequalities are now checked in [ActionCost](../../lean/Ste/Operational/Literature/R43/ActionCost.lean). The numerical value is a hand calculation. It shows why a pairwise conflict graph alone misses information that a task requires.

## 2. How much extra information does the task require?

**Checked in Lean.** Let $s$ be the statistic to retain, $A(w)$ the actions permitted at world $w$, and $c$ any cost on information partitions that never increases when cells merge. Let $T$ range over all partitions. At every budget $b$, these conditions are equivalent.

1. Some $T$ costs at most $b$, determines $s$ and admits a common safe action in each cell.
2. Some policy $f$ satisfies $f(w)\in A(w)$ everywhere and the partition by the pair $(s,f)$ costs at most $b$.

Choose one safe action per observed cell. Two worlds in the same cell have the same statistic and chosen action, so the paired reading only merges cells. Conversely the pair records its own safe answer. See **joint_policy** and **joint_budget** in the Lean audit. This reduction allows arbitrary action relations. If readings must come from a restricted sensor family, the paired reading may require an additional realizability proof.

**Local consequence.** Take $s=P/Q$ for two positive laws. First test whether $\bigcap_{w\in C} A(w)$ is nonempty on every occupied ratio fiber $C$. Wherever it is, no extra distinction is needed. Where it fails, refine within the fiber. For a unique answer $a(w)$ the pair $(s,a)$ is the coarsest joint solution. Multiple safe answers can give competing policies.

**Shannon target, now checked.** See [the minimum theorem](../../lean/Ste/Operational/CompressedCost.lean) and [local optimization](../../lean/Ste/Operational/Literature/R43/Local.lean). In a finite model with a law on worlds, the chain rule suggests the incremental cost

$$\min_{f\ \mathrm{valid}} H(s,f)-H(s)
  =\min_{f\ \mathrm{valid}} H(f\mid s).$$

Assume nonempty finite action menus and full support. With unrestricted policies each ratio fiber can be optimized independently, then weighted by its probability. A task can require one extra bit in a rare fiber and almost nothing on average. The worst local cost still sees that bit. This gives two precise versions of a high-water mark. A requirement that actions agree across overlapping contexts is where the independent optimization can break down.

**Which information survives the graph quotient?** On an occupied operator–datum graph label an edge by $\ell(t,x)=\log(P(t,x)/Q(t,x))$. The existing graph quotient forgets vertex potentials. A zero class permits $\ell=u(t)+v(x)$. Recovery from $t$ alone requires constancy within each row. In the four-world example the log ratio depends only on $t$, so its class vanishes even though $x$ fails to recover the ratio. A useful next test is to compare the quotient by row functions with the quotient by both vertex spaces and identify the extra ambiguity using common information in degree zero. This is a proposed comparison. Lazarev supplies no identification with Vigneaux's conditioning cocycle.

**What changes when we insist on coherence?** In the triangle, distinguish the cost of a safe partition from the cost of enforcing agreement of the three local policies. If agreement forces each local policy to split some of its cells, compare the minimum extra entropy with the obstruction to a global choice. This is a concrete question for the STE complex.

**Reading order.** Start with [Reid and Williamson, Theorem 10](https://www.jmlr.org/papers/volume12/reid11a/reid11a.pdf) for the matched binary loss that realizes a divergence as improvement in risk. Then compare Blackwell's quantification over decision problems and Le Cam's approximation question with a single STE action relation. A guarantee in expected loss will need an explicit bridge to safety at every feasible world. Keep R38's uniqueness theorem and R39's full analytic classification deferred.

## 3. The main argument, with hypotheses

Write $m=\mu(X)>0$, $P=\mu/m$, $r=dP/d\nu$, $Y=\{r>0\}$, with finite $\nu$ and $\mu\ll\nu$. The functional in (4) is

$$H_{g,h}=h(M_g(r)),\qquad M_g(r)=g^{-1}(E_P g(r)).$$

Here $h$ is continuous strictly decreasing and $g$ continuous strictly monotone. Work where the integrals exist. The mean in the disjoint-sum postulate uses $\varphi$ on entropy values, so $g=\varphi\circ h$. Keeping $g$ fixed and changing $h$ preserves rankings. Keeping $\varphi$ fixed can change the test.

**Theorem 2.16, pp. 7, 21–23.** Postulate A says that proportional measures uniquely attain the reference maximum up to scale and that equal reference masses give equal maxima. Its crucial identity is $E_P(1/r)=\nu(Y)$. Thus the harmonic mean of $r$ is $1/\nu(Y)\ge 1/\nu(X)$. For increasing $g$, strict Jensen applied to $u\mapsto g(1/u)$ gives $M_g(r)\ge 1/\nu(Y)$ if that map is strictly convex. For decreasing $g$ use strict concavity. Applying $h$ reverses the inequality. Equality needs both a constant density on the occupied support and full reference mass there. Conversely realize any positive two-point test as a density by taking $d\nu=dP/r$. The strict equality clause forces strict Jensen. Page 23 explicitly identifies mean comparison as classical.

**Theorem 2.18, pp. 7–8, 23–26.** The classification also assumes invariance under relabeling, atomic continuity, normalization, restriction to effective support and continuity under simple approximation in the generator coordinates (Definition 2.17). The last condition needs a specified generator and an integrable transform. Specify those explicitly in any translation.

1. For a positive simple density, rescale the reference on cell $A_i$ by $1/P(A_i)$. The local input is proportional to this reference, of mass $1/r_i$. Postulate A fixes its value to $h(r_i)$. The weighted sum convention in Remark 2.4 restores the original reference exactly. Generalized averaging gives (4). Lemma 5.1 approximates in $L^1$ after applying $g$.
2. Atomic products force $h(rs)=h(r)+h(s)$. Continuity and fair-pair normalization give $h=-\log$.
3. Independent products make the mean multiplicative. Constant factors give homogeneity, hence power or geometric means. A power exponent $k$ corresponds to Rényi order $p=k+1$. Strict admissibility gives $p>0$. At $p=0$ the harmonic mean fails the strict test.
4. Internal products multiply two positive functions on the **same** space. Swapping two unequal values on two equiprobable points makes the product constant and forces the geometric mean. For the alternative arithmetic disjoint-sum axiom, take $\varphi$ to be the identity in steps 1–2. This supplies the reference-space argument behind the short citation of Rényi on p. 26.

**Proposition 3.3, pp. 12–13.** For equivalent probability laws with finite divergence, let $\epsilon$ be the sign of monotonicity of $g$. Then $F_g(t)=\epsilon(tg(t)-g(1))$. The perspective transform identifies strict convexity of $F_g$ with the reciprocal test above. Under the joint law $Q(dx)K(x,dy)$ the output ratio is the conditional expectation of the input ratio given the output. Jensen decreases divergence. Equality holds exactly when the input ratio is recoverable almost surely from the output. The converse merges two atoms, using a third to normalize the ratio. The strict equality clause is essential. With $g=\log$ the relative entropy in this convention is **negative** KL and increases under processing. In R38 the entropy of labels decreases under a deterministic map. The two experiments use different references.

**Finite proof to do next.** For a deterministic reading $T$, prove the output ratio is the $Q$-weighted mean on each occupied fiber. Prove the strict Jensen equality case there. The target is equivalence between zero divergence loss and refinement of the partition by equal likelihood ratios. General Markov kernels can wait.

## 4. Which question did Rényi ask?

[Rényi 1961, pp. 547–552](https://digitalassets.lib.berkeley.edu/math/ucb/text/math_s4_v1_article-27.pdf) uses incomplete finite distributions with total mass at most one. Concatenation is allowed when the combined mass still fits. His normalization assigns one bit to a **single** atom of mass one half. On p. 552, after (2.12), he asks which generalized means are compatible with additivity. His later Theorem 3 concerns information gain.

[Csiszár 2008, §2.2, p. 265](https://doi.org/10.3390/e10030261), cited by Lazarev, gives the missing trail. I checked both originals.

* [Daróczy 1963, pp. 381–388](https://doi.org/10.1007/BF00533413) names Rényi's page 552 on p. 382 and gives an affirmative answer. The Hauptsatz uses postulates 2–5 and recovers symmetry. The dilation equations (27)–(32) on p. 387 lead to the affine and exponential choices on the entropy scale. In density coordinates these correspond to logarithmic and power generators. Do not import Lazarev's strict order restriction into these hypotheses.
* [Daróczy 1964, pp. 203–210](https://doi.org/10.1007/BF01897038) treats complete distributions. The admissible class on p. 204 includes the endpoint requirement that $x u(x)$ extend continuously to zero with value zero, where $u$ is the transformed surprisal. Satz 2, pp. 208–209, combines the generalized mean form with product additivity and obtains Shannon or positive-order Rényi.

Neither article appears among Lazarev's 52 entries. The 1975 Aczél–Daróczy book does. Read Question 2.3 (p. 4) as the classical question, Question 2.6 (p. 5) as the changed question under Postulate A. Remark 2.21 (p. 8) distinguishes the two. The abstract compresses them. I would cite Daróczy for the first and Lazarev for the second. The evidence here does not establish priority for every part of the second.

**A proposed translation to test.** For incomplete weights $p_i$ summing to $m>0$, set $\mu_i=p_i$ and choose reference $\nu_i=1/m$ at every atom. Then $d(\mu/m)/d\nu=p_i$. On products the references multiply. In a disjoint sum, Lazarev multiplies each reference by $m_j/m$, giving $1/m$ throughout. For the log scale a singleton of mass $x$ now has entropy $-\log x$. Fixed counting measure instead gives zero for that singleton. Lazarev normalizes a fair pair against counting measure. This translation explains how the formulas meet and where an equivalence of axiom systems would still need proof.

## 5. Proof conditions for future use

**Use strict Jensen in the Lean formulation.** The sufficient differential test of Corollary 3.1 stands. The following paragraph on p. 11 asserts pointwise positive second derivative for smooth strictly convex $F_g$. The paragraph after Proposition 3.2 on p. 12 also claims equivalence. Take

$$g(t)=t^3-4t^2+6t-4,\qquad t g(t)-g(1)=(t-1)^4.$$

The generator is strictly increasing, its reciprocal composition strictly convex on the positive reals, and $F_g$ smooth and strictly convex. Yet $F_g''(t)=12(t-1)^2$ vanishes at one. See the declarations from `g_strict` through `flat_at_one`. Use strict Jensen directly, or for a twice continuously differentiable function require nonnegative curvature with no nontrivial interval of zero curvature. The counterexample leaves Theorem 2.16 and Proposition 3.3 intact.

**Proposition 3.2, pp. 11–12.** For strictly convex differentiable $F$ with $F(1)=0$, the representation test is a finite lower bound on $D(t)=tF'(t)-F(t)$. The proof's derivative shortcut can be justified here. For $0<s<t$, the strict tangent inequality at $t$ gives $D(t)-D(s)>s(F'(t)-F'(s))\ge0$. Thus a zero numerator in the derivative of the proposed increasing generator would force negative values to its left.

**Two places to fill in before mechanization.**

* On pp. 19 and 25, the cited norm and convex-mean results alone leave out exponents below one. Use homogeneity to make $u\mapsto g(cg^{-1}(u))$ preserve all binary averages. Hence $g(cx)=a(c)g(x)+b(c)$ with continuous positive multiplicative slope. The slope is $c^k$. For a nonconstant slope, commuting two dilations determines the intercept up to a shift. Unit slope gives a continuous additive law in log coordinates. This route also connects to Daróczy.
* Proposition 5.5 (pp. 28–29) derives generalized averaging from compatibility, intensivity, symmetry, interval range independent of mass, continuity and strict coordinate monotonicity. Kitagawa's 1934 opening axioms include zero weights and a many-input family. Supply that translation or work with equal unit masses, use grouping to construct the many-input means, and replicate blocks for integer weights. Replicating both blocks preserves the result by idempotence and regrouping. Extend from rational to real masses by continuity. This is a proof route pending verification.

**Domain checks.** A two-sided limit at order one (pp. 6–7) needs attention to Lemma 4.2. On positive integers let $P(n)$ be proportional to $n^{-3}$ and $\nu(n)=P(n)e^{-n}$. Then $r=e^n$, $E_P\log r$ is finite, and $E_P r^a$ diverges for every $a>0$. Finite Shannon entropy alone cannot justify the right limit. Remark 5.2 concerns nested finite observations with a convergence hypothesis. Remark 5.3 and the p. 28 footnote exhibit a penalty for unused reference mass, explaining why support restriction is substantive.

**Applications, pp. 13–16 and Table 1.** Example 2.22 and the Sharma–Mittal discussion distinguish ranking distributions from adding entropy values. Proposition 3.5 weights the estimating equation by $t|g'(t)|$ under differentiation and interiority assumptions. For arctangent this tends to zero at both tails. A bound on that factor alone gives no bound on the model score or estimator bias. Corollary 3.6 builds generators by integrating kernels with derivative sign tests. These are useful ways to vary the numerical cost after settling the equality criterion.

The [reference register](Lazarev-references.tsv) records all 52 printed entries, where they occur and a specific use for each. I checked selected passages in 14 works and opening material in five more. For the remaining 33 I assessed the citation in context. The [copy register](Lazarev-copies.tsv) tracks supplementary editions. A citation's presence establishes neither its validity nor a Lean proof. The R39 results are independent of the paper's classification and do not close any of the 498 project cards.
