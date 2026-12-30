# Shared binary tests · primary-source comparison

[The open conjecture and SD2–3](SharedDecision.md) · [R51: binary decisions and postprocessing](DecisionSufficiency.md) · [R52 source manifest](../../sources/operational-knowledge/gushchin2017integrated/source.json)

## R52 · Gushchin and Borzykh

Alexander A. Gushchin and Dmitriy A. Borzykh, *Integrated quantile functions: properties and applications*, *Modern Stochastics: Theory and Applications* 4(4) (2017), 285–314, [DOI 10.15559/17-VMSTA88](https://doi.org/10.15559/17-VMSTA88). This reading uses the 30-page publisher version of record (8 December 2017), SHA-256 `a966e8541e57ec0b0761d9fe2cd04732d8797a0be7184a65d4c61bf0b3e8bfe9`. The verified private asset is `/workspace/scratch/operational-knowledge-sources/gushchin2017integrated/original.pdf`; the publisher identifies CC BY 4.0. Pages 288 and 304 were checked against the displayed PDF. Review by a second reader remains pending.

The paper studies integrated distribution and quantile functions and their convex duality, then derives known comparison results for **two-hypothesis** statistical experiments. In §2.1, Definition 1, printed p. 288 (PDF 4), it sets `J_X(t) = ∫₀ᵗ F_X(s) ds`. Theorem 1(iii), equations (7)–(8), gives for every real-valued random variable

`J_X(t) = E[(t-X)₊ - X₋] = E[(X-t)₊ - X₊ + t]`.

The differences are bounded for fixed `t`; no integrability of `X` is required in that theorem. For **integrable** `X`, Corollary 1, printed p. 289 (PDF 5), identifies the stop-loss transform `H_X(t) = E[(X-t)₊] = J_X(t) + E[X₊] - t` and the absolute potential `U_X(t) = -E|t-X| = t - E|X| - 2 J_X(t)`. Infinite first moments can make the unnormalized stop-loss or absolute transform uninformative; the paper's normalized `J` avoids that pitfall.

In §4, pp. 301–304 (PDF 17–20), an experiment has two probability hypotheses `P,P'`, and a randomized test `φ` ranges in `[0,1]`. The test region is `{(E_P φ,E_P' φ)}`. The risk curve `r(u)` minimizes second-kind error at fixed first-kind error `u`; Proposition 1 represents it as the integrated quantile of the negative likelihood ratio under `P`. Their likelihood ratio is the derivative of the **P-absolutely-continuous part** of `P'`, not an assumption that `P' ≪ P`. Equation (26) gives the minimum Bayes risk from `J`, and Proposition 2, p. 304, proves equivalence of inclusion of test regions, pointwise comparison of risk curves, pointwise comparison of minimum Bayes risks, and a decreasing-convex order of the likelihood-ratio laws. A smaller risk means a more informative experiment. This is a comparison of **two hypotheses**, with arbitrary observation spaces; R51 compares arbitrary finite state sets for **two actions**. Neither statement automatically supplies one common payoff valid for all contexts.

### Finite shared-test consequences to prove

These are finite derivations motivated by R52, not results asserted as source theorems. SD2 and SD3 have since been checked in Lean as described below; independent review of the source comparison remains pending.

1. **SD2, absolute-value form.** Let `m_i(a)` and `n_i(c)` be the fine and common conditional means of two fixed bounded rewards, with `c` the common label of `a`. By calibration, `E_a[m_i(a)] = E_c[n_i(c)]` for each `i`. Applying `max(x,y) = (x+y+|x-y|)/2` and cancelling the linear terms gives

   `G(f₀,f₁) = (E_a|m₁(a)-m₀(a)| - E_c|n₁(c)-n₀(c)|)/2`.

   This is an aggregate comparison of the two optimized policies, not a pointwise equality of predictions. It requires the same two payoff functions in all contexts.

2. **SD3, shared sure-payoff thresholds.** Fix one score `f : B → [0,1]`. Set `U(a)=⟨p_a,f⟩` and `V(c)=⟨q_c,f⟩`; then `0 ≤ U,V ≤ 1` and `V=E[U|C]`. For each `t ∈ [0,1]`, the same two rewards `f` and the constant `t` are used in every context. Their optimized gain is

   `G_t = E_a[(U(a)-t)₊] - E_c[(V(c)-t)₊]`.

   The basic finite identity `∫₀¹ (x-t)₊ dt = x²/2` gives

   `∫₀¹ G_t dt = (E[U²]-E[V²])/2 = E[(U-V)²]/2`.

   The second equality uses `V=E[U|C]`, including `E[UV]=E[V²]`. In a finite model all sums are finite and `t ↦ G_t` is continuous, so some **single shared** `t` attains at least the interval average. This is a fixed-score squared-prediction gain, not the proposed entropy/rank lower bound. The latter still needs a score with a suitable projection, the balance hypotheses and the remaining SD4–6 estimates. If `f` or `t` may vary with the common label, the resulting statement addresses a different, easier optimization and cannot be substituted here.

The checked Lean proof takes a finite-quadrature route: `STE.Operational.SharedDecision.Model.value_eq_abs` proves SD2 in [Binary.lean](../../lean/Ste/Operational/SharedDecision/Binary.lean). `STE.Operational.SharedDecision.quadrature` in [Quadrature.lean](../../lean/Ste/Operational/SharedDecision/Quadrature.lean) constructs a finite-sample linear functional exact on the stated hinges and their finite linear combinations; it is not asserted to be a general integral. In [Threshold.lean](../../lean/Ste/Operational/SharedDecision/Threshold.lean), `Model.cross_moment`, `Model.threshold_average`, and `Model.exists_threshold` prove the variance identity and select one shared threshold from endpoints or finitely many predicted values. The integral display above is a conventional interpretation of this finite identity, not a separate measure-theoretic Lean result. The support-function analogy for a finite channel is `sup_{0≤t_j≤1} Σ_j d_j t_j = Σ_j(d_j)₊ = (Σ_j d_j + Σ_j |d_j|)/2`. R51 Proposition 9 already supplies the channel-zonotope comparison; R52 supplies the distinct scalar integrated-transform and two-hypothesis viewpoint. These source comparisons do not identify either zonotope with our incidence cohomology.

## Search and access log

On 2026-12-30, searched the existing `refs.bib`, `Sources.md`, source claims and local manifest inventory for Gushchin, Borzykh, Koshevoy, Mosler and stop-loss. The Gushchin–Borzykh DOI and journal issue were verified through Crossref and the publisher, and the original publisher PDF was checked using `pdfinfo`, SHA-256, extracted text and two displayed pages. The paper is R52 rather than a duplicate of R49's proper-loss survey or R51's finite-channel geometry.

A second candidate, Gleb Koshevoy and Karl Mosler, *Lift zonoids, random convex hulls and the variability of random vectors*, Bernoulli 4(3) (1998), DOI [10.2307/3318721](https://doi.org/10.2307/3318721), was located through Crossref and Semantic Scholar. The Project Euclid PDF endpoint returned a browser-blocking HTML page instead of a PDF; that response was discarded. Its primary text was not inspected and no theorem or source ID is attributed to it. An accessible original or author copy would be needed for a second primary-source annotation. This search does not establish priority or novelty.
