# What information do the task and the data give each other?

*Research notes on Hunt, Sands and Stucki (R22) and Pawlak (R23). These modules are integrated as OD.01–12 in the [merged queue](proof-queue.tsv).*

## The question in both directions

Given a task, which distinctions between possible worlds matter? Given the possible worlds, which distinctions between tasks matter? The same relation answers both questions. Let $R(t,x,a)$ mean that action $a$ is valid for task $t$ on input $x$. Ordinary operators fit by taking $R(t,x,a)$ to mean $a=t(x)$. A tolerance or several acceptable outputs give a relation instead.

Write $M(t,x)=\{a:R(t,x,a)\}$. Two partitions now arise from the information available.

- On possible inputs $U$, two tasks agree if $M(s,x)=M(t,x)$ for every $x\in U$.
- For possible tasks $V$, two inputs agree if $M(t,x)=M(t,y)$ for every $t\in V$.

Shrinking either possibility set can merge classes on the other side. The Lean statements are **tasks_restrict** and **data_restrict**. If all answers allowed by $s$ are also allowed by $t$ at each input in $U$, then every action justified under $s$ remains justified under $t$ on every subset of $U$. The converse follows by testing singletons (**task_order**). Thus the tasks have a local preorder determined by the data.

For a joint uncertainty set $C\subseteq T\times X$, the justified actions are

$$
\mathcal A(C)=\bigcap_{(t,x)\in C} M(t,x).
$$

When $C=V\times U$, this becomes an intersection of the per-task answers on $U$ (**rectangle**). Evidence can also constrain the way tasks and data occur together.

### An example where their relationship is the entire answer

Let $t=0$ select Boolean negation and $t=1$ select the identity. Evaluate the selected function on the bit $x$.

| Operator | Input 0 | Input 1 |
|---|---|---|
| Negation, $t=0$ | **1** | 0 |
| Identity, $t=1$ | 0 | **1** |

Suppose the only observation is $t=x$. Either operator is possible and either input is possible. The two possible pairs both give 1. Replacing those pairs by the product of their projections admits all four cells and destroys the common answer. **correlation_matters** verifies both projections, operational success on the diagonal and failure on the product. This is a qualitative distinction. No distribution is required.

**preserve_menu** identifies the coarsest partition preserving *all* valid actions on joint states. It is the kernel of $(t,x)\mapsto M(t,x)$. The earlier **Sufficient** predicate only asks for *one* action common to each cell. A cell may meet that test even if its members have different menus. This distinction matters when studying minimal sufficient observations.

## R22 · What a provisional observation permits

[Sebastian Hunt, David Sands and Sandro Stucki, *Reconciling Shannon and Scott with a Lattice of Computable Information*](https://doi.org/10.1145/3571740), PACMPL 7, POPL, Article 68 (2023). [Uploaded edition](../../sources/operational-knowledge/hunt2023loci/original.pdf). Luna read the article against the existing observation and cohomology modules. The following page numbers use its article pagination.

| Passage | What to carry forward |
|---|---|
| Definitions 1–2, Propositions 1–2, pp. 5–6 | For exact outputs the knowledge set is a fiber. Reverse inclusion orders information by the distinctions it makes. Our deterministic recovery maps use realized values. |
| §3.1 and Definition 6, pp. 8–9 | For a provisional output $d$, retain $K_f(d)=\{y:d\le f(y)\}$. Definition 6 takes $d=f(x)$. The order denotes computational progress. Continuity here means preservation of existing directed suprema. |
| Definitions 7–9, Proposition 4, Theorem 1, pp. 10–11 | The ordered kernel relates $x$ to $y$ when $f(x)\le f(y)$. Its symmetric part is the ordinary kernel. The paper characterizes the preorders realizable by Scott-continuous maps and orders them by reverse inclusion. |
| Proposition 5, p. 11 | More informative observations shrink the surviving sets. Our **all_tasks_iff** gives a task test at each world. Inclusion of possible-world sets holds exactly when every justified single-action predicate transfers. The test allows arbitrary predicates, including ones that need not be effectively observable. |
| §3.8, pp. 13–15 | Propositions 7–8 use a Galois connection to test realizability. Theorem 2 translates relation-preservation claims. The project has yet to formalize that translation. |
| §3.9, pp. 15–17 | Two separate obstacles to postprocessing occur. A decoder on realized values can fail to extend monotonically to all outputs. A monotone decoder can also fail to preserve a directed limit. |
| §4.3, pp. 19–21 | Definition 14 tests for a common future extension. This symmetric relation can fail transitivity. It differs from sharing a valid action unless a separate comparison is proved. Definition 15 and Proposition 9 address composition. |
| §§4.5–6, pp. 23–28 | The powerdomain construction in Theorem 3 uses finite posets. The paper addresses qualitative information. Entropy, sheaf gluing and cohomology require further arguments. |

**Luna’s suggested regression test.** On odd inputs let one parity program emit no defined answer and a second emit false. Both emit true on even inputs. Their equality kernels coincide. The first program's bottom observation leaves every input possible, whereas false leaves only odd inputs (§3.2). A complex built solely from the equality kernels cannot record this difference. A natural next test is to index the existing STE incidence complex by the surviving worlds at successive observations. The full parity example and this comparison remain open.

### A stage at which a decision becomes justified

In §3.9, Counterexample 2, the first stream leaves $K_n=\{0\}\cup\{x:x>n\}$ after $n$ events. Only zero survives their intersection. No finite prefix justifies asserting zero. **limit_only** formalizes precisely this consequence, leaving the stream semantics and the no-postprocessor theorem open.

Here is our compactness observation. Fix an action $a$ and write $B_a=\{x:\neg R(x,a)\}$. Then $a$ is justified on $K$ exactly when $K\cap B_a$ is empty. Applying Mathlib’s finite intersection criterion yields **compact_iff_finite_evidence**.

> $B_a$ is compact if and only if, for every family of closed evidence sets, justification of $a$ on their intersection implies justification on the intersection of some finite subfamily.

This statement permits inconsistent evidence. **operational_stage** separately requires a surviving world. For nonempty directed refinements, one stage refines any finite group of stages. For readings with a least upper bound $d_*$, **cone_lub** identifies $K_f(d_*)$ with the intersection. With closed stage cones and compact $B_a$, **certify_lub** gives

$$
a\in\mathcal A(K_f(d_*))\iff
\exists i,\ a\in\mathcal A(K_f(d_i)).
$$

The argument applies equally to joint task–input states. A stage need not be a finite computation unless the indexing model says so. The theorem supplies neither an algorithm for finding the stage nor a common deadline. Closedness is an explicit hypothesis. Scott continuity alone does not supply it. For example, a principal upward set need not be Scott closed. The compactness result is our application of a classical criterion, with no novelty claim.

## R23 · Where Pawlak fits

[Zdzisław Pawlak, *Rough Sets*](https://doi.org/10.1007/BF01001956), International Journal of Computer & Information Sciences 11(5), 341–356 (1982), §§2.1–2.2, pp. 342–344. The [edition record](../../sources/operational-knowledge/pawlak1982rough/source.json) identifies the private publisher scan.

For an equivalence partition $P$, let $L_P(S)$ be the union of cells contained in $S$, and $U_P(S)$ the union of cells meeting $S$. These are interior and closure in the partition topology (**lower_interior**, **upper_closure**). Page 342 defines composed sets using finite unions. We use arbitrary unions for the topology when the quotient is infinite.

- **Information generates the topology.** Refinement $P\le Q$ in Lean is equivalent to $L_Q(S)\subseteq L_P(S)$ for every $S$ (**refinement_iff**). This recovers the partition order from the lower approximations.
- **Information bounds action.** For $D_a=\{x:R(x,a)\}$, membership in $L_P(D_a)$ is justification of $a$ at that cell. Sufficiency is exactly $\bigcup_a L_P(D_a)=X$ (**lower_action**, **sufficient_iff_cover**).
- **Carlson and STE.** The existing [HyperFrame](../../lean/Ste/HyperFrame.lean) uses identical property signatures to define indiscernibility. Every feasible set formed by intersecting those same properties is already exact for that partition (**feasible_exact**). A task can still distinguish worlds with the same signature if it asks about a property outside that family.

Pawlak gives a precise baseline for exact observations. For provisional readings the future relation is directional. The next topological question is which locally justified decisions can actually be recognized from a finite observation.

## Reproduce the module audits

From the project’s Lean directory, run the following against the pinned dependencies.

~~~sh
lake build Ste.Operational
for file in R22 R23 TaskData
do
  lake env lean "../plans/operational-knowledge/$file.lean" || exit 1
done
~~~

[Ordered knowledge](R22.lean) · [Pawlak](R23.lean) · [Task and data](TaskData.lean). The corresponding reports are [R22](declarations-R22.txt), [R23](declarations-R23.txt) and [TaskData](declarations-TaskData.txt). Each file contains its own type and axiom checks. These experiments cover the named statements. Full source inventories, formal comparison with the entire LoCI lattice and independent source review remain open.
