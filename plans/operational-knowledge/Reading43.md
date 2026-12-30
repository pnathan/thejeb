# How much of a world must we distinguish to act?

**STE and Shannon · working notes R43–46**

[Proof signatures](declarations-Contexts.txt) · [Merged queue](Queue.md) · [Annotated bibliography](../../annotated-bibliography.pdf)

**The useful distinction is between how many worlds remain, how much uncertainty remains, and how much of it matters for an action.** The first paper suggests a count. The thesis suggests comparing entropies across contexts. A task gives a third quantity. We can now compare all three in one finite model.

## 1. The price of one justified choice

Work on the nonempty finite set of worlds left by STE. Give every retained world positive probability. A reading $S$ partitions these worlds into cells. Let $N(s)$ be the number of feasible worlds in the cell observed as $s$. Write $A(w)$ for the nonempty menu of valid actions at $w$. A policy $f$ must choose $f(w)\in A(w)$ everywhere.

With one decoder and unrestricted deterministic readings, define the extra cost to be the minimum entropy of a reading that preserves $S$ and permits a valid choice, minus $H(S)$. In nats, Lean checks the following comparison.

$$
0\le C(A\mid S)=\min_{f\ \mathrm{valid}}H(f\mid S)
\le H(W\mid S)\le \mathbb E[\log N(S)].
$$

* **Why a minimum exists.** Every sufficient reading that preserves $S$ can be coarsened to the pair $(S,f)$ for a suitable valid policy. Conversely this pair works. Only finitely many partitions occur, even with infinitely many possible actions. The chain rule gives the incremental cost. See [policy_gap, incremental_budget and incremental_minimum](../../lean/Ste/Operational/CompressedCost.lean).
* **When action is free.** Each cell has one action valid at all its worlds. Different cells may choose different actions. No single global answer is required.
* **When action costs full recovery.** Within each cell, distinct worlds have disjoint menus. If a pair shares even one action, a policy can merge that pair. These are exact endpoint tests in [min_zero and min_full](../../lean/Ste/Operational/Literature/R43/ActionCost.lean).
* **When counting is exact.** All worlds in each cell have the same weight. Different cells may have unequal masses. The proof averages weights within each cell and uses the strict log inequality. See [block_uniform_iff and scope_balance](../../lean/Ste/Operational/Literature/R43/Extensions.lean).

**An intermediate case.** Three worlds have menus $\{a,b\},\{b,c\},\{c,a\}$. The reading is constant. No pair forces a distinction, yet the triple does. The Lean theorem **Extensions.triangle** proves that the minimum is strictly between zero and full recovery for every positive law. This is why a pairwise conflict graph can miss a task's information requirement.

## 2. Where local optimization stops working

**Disjoint cells.** The [local_optimum theorem](../../lean/Ste/Operational/Literature/R43/Local.lean) gives an exact local test. For a fixed reading and an everywhere-valid policy, global optimality is equivalent to minimizing the contribution of each cell to conditional entropy. A competitor need only be valid on the cell being tested. Replacing a policy there leaves every other contribution unchanged. The theorem allows unrestricted policies. A restricted sensor family or a rule shared by controllers needs another argument.

**Overlapping contexts.** Take three binary variables $A,B,C$. The available contexts are the three pairs. On each edge sample a fair first bit and either copy it or flip it for the second. Every singleton marginal is fair. Every pair has the same entropy as one fair bit. Label the three edges by bits $a,b,c$ in order $AB,BC,AC$, with 1 for a flip.

The [Lean parity test](../../lean/Ste/Operational/Literature/R44/Triangle.lean) constructs a joint law exactly when $c=a\mathbin{\oplus} b$. Necessity follows from any positive-mass triple. For sufficiency start at a fair bit and apply the first two edge instructions. This classifies all eight patterns.

* Copy on every edge. One fair bit supplies the entire joint law.
* Flip on every edge. Each pair still has two possible outcomes with the same probabilities. The three flips around the cycle preclude a joint law.

The obstruction is invisible in the scalar entropy at every available context. Even agreement of overlap distributions is insufficient. The all-flip support is the known triangle in [Abramsky, Mansfield and Barbosa, pp. 8–9](https://doi.org/10.4204/EPTCS.95.1). Their paper also discusses limitations of cohomological detection. Our Lean proof tests extension of probability laws directly. It does not compute their cohomology class or assume quantum realizability.

**Separate controllers.** [OD.52–55](../../lean/Ste/Operational/Compressed.lean) hold the four worlds fixed. Split one endpoint of a square to make a path. Give one edge target 1 and the others 0. On the path, a row and a column controller can contribute rational numbers summing to the target. Merging the split endpoints recreates a square. The joint partition remains discrete and its Shannon entropy stays fixed under every positive law. The alternating sum now forbids a local solution. Lean checks that the descended target has a nonzero rational incidence $H^1$ class.

Here the parity test and the rational additive obstruction both concern cycles. They use different coefficients and different tasks. A comparison map remains a research question.

## 3. What to take from the sources

**R43 · [Saraiva, Haeusler and Lima, v2](https://arxiv.org/pdf/2611.37336v2).** In a compressed derivation, certain selectors can vary while a fixed witness of closure failure remains unchanged. Definition 1 on p. 4 and Proposition 1 on p. 8 identify the base-two logarithm of the number of global assignments with the sum of the log sizes of the free selector domains. The product presheaf uses projection restrictions. In Lean **free_choices** uses natural logs and requires an explicit bijection between a cell of feasible extensions and that product. For correlated choices use the actual cell count.

Theorem 1 uses collapse propagation and frontier hypotheses. The quantitative premise in Theorem 2 on p. 8 is particularly interesting for a high-water mark. For $L$ input bits and $M$ distinct extensions preserving the witness, the certified fraction is at least $M/2^L$. A deficit $L-\log_2 M$ of at most $C\log_2 m$ therefore suffices for a lower bound of $m^{-C}$. The comparison depends on a specified ambient encoding and counting measure. The paper's proof-compression and quantum-verification claims remain outside the checked finite comparison.

**R44 · [Constantin, Oxford DPhil, requested v1](https://arxiv.org/pdf/1510.02561v1).** Read Chapter 2 first. Equation (2.2.2), printed p. 25, PDF p. 39, compares distributions restricted to overlaps. Proposition 2.2.5, printed p. 27, PDF p. 41, discusses the global hidden-variable realization. [Abramsky and Brandenburger, Theorem 8.1, pp. 23–24](https://arxiv.org/pdf/1102.0264v7) give the equivalence with factorizable models. The finite incidence matrix in §2.2.3 suggests a test of marginal extension before choosing a world law.

Definition 7.2.3, printed p. 128, PDF p. 142, assigns a Shannon entropy to each commutative measurement context. In the classical STE setting **scope_orders** proves that refining a scope increases observed entropy weakly and decreases the number of feasible extensions pointwise. Constantin's Appendix A, pp. 151–154, examines failure of subadditivity at entangled contexts. Refinement and composition require separate hypotheses. The Lean comparison uses classical partitions on one support.

## 4. Two reference trails worth pursuing

**R45 · [Haeusler, Barros Jr. and Callou, v5](https://arxiv.org/pdf/2206.02300v5), R43 reference 9.** Definition 12, pp. 31–32, specifies the colored derivation graph and ancestor data. Definition 23, p. 49, imposes validity conditions. Theorem 21, p. 58, concerns a restricted family of compression rules. A useful STE test would track exactly which selector combinations survive the constraints. Start with a relation of valid tuples. Compare its projections with the full product and measure the loss due to dependencies.

**R46 · [Constantin and Döring, v1](https://arxiv.org/pdf/1208.2046v1), R44 reference 54.** The authors reconstruct the density matrix from the full contextual entropy profile in Hilbert dimension at least three. On pp. 2–4 they minimize over maximal contexts and test projections against their complements. The ability to choose contexts matters. The binary triangle only supplies a fixed sparse family of pair measurements with no joint law assumed. These two problems impose different conditions.

**Lean comparisons and next steps**

1. **Classical reconstruction, checked.** On a fixed labeled support of at least three worlds, a strictly positive law is determined by the entropy of each singleton-versus-complement reading. Each test leaves two possible weights, $p$ and $1-p$. If a weight changes, normalization forces another change. The sums of those two weights under the two candidate laws would then add to two, impossible because both laws give positive mass to a third world. With two worlds, swapping unequal weights preserves both entropies. See [reconstruct_law and two_world_swap](../../lean/Ste/Operational/Literature/R43/Reconstruction.lean) and the [audit](AuditPrediction.lean). This proves a finite classical comparison. R46 concerns density matrices and a different family of contexts.
2. **Task reconstruction.** Fix the support and action menus. For a family of readings, ask whether equal entropy profiles force equal optimal action costs even when they leave the world law ambiguous. This weakens full reconstruction in a way that can be tested on finite examples.
3. **Overlaps.** Keep the parity labels on binary edges and compare the cycle condition with existence of vertex labels whose differences give those edge labels over the two-element field. Separate the statement about support from the additional assertion about extending distributions.
4. **Conditioning.** V.10–13 check composition, pullback and measurability of the conditioning action. V.14–21 check natural cochains, the measurable entropy cocycle and a nonzero class in the presence of a fair binary law. Comparison with graph cohomology remains open.

**Evidence boundary.** The project [audit](AuditContexts.lean) checks the finite results named above. The source annotations cover selected passages and await independent review. These notes make no priority claim.
