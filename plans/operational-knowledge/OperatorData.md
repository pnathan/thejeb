# Which distinctions make an outcome possible?

**STE supplies feasible pairs. Shannon orders the readings. The rule for combining actions determines which outcomes those readings can realize.** The [merged queue](proof-queue.tsv) contains OD.01–65. OD.01–44, OD.52–55 and OD.64–65 have local Lean checks. The [literature comparison](PriorArt.md) records where to expect prior art.

## The smallest example

A task holder sees a bit t. A data holder sees a bit x. Each contributes a rational amount based only on their own reading. Their sum must hit the prescribed entry. All four pairs are possible.

| t, x | 0, 0 | 0, 1 | 1, 0 | 1, 1 |
|---|---:|---:|---:|---:|
| First target | 0 | 1 | 1 | 2 |
| Second target | 0 | 2 | 2 | 1 |

Swapping the labels 1 and 2 preserves the partition of the four worlds. Both targets identify exactly the same pairs of worlds and therefore have equal entropy under any fixed law. The first target is achieved by contributing each bit. For an additive table, the sums of the two diagonals must agree. In the second they are 1 and 4. Even perfect separate readings cannot repair that discrepancy. A joint decoder allowed to apply the final swap would change the task.

[OD.44](../../lean/Ste/Operational/TaskOutcome.lean) checks equality of the target partitions and the two different class tests. This isolates the **action law** as part of the problem. [OD.64–65](../../lean/Ste/Operational/Recoding.lean) prove that a rational recoding preserves all additive two-by-two tables exactly when it is affine. A nonzero slope also reflects implementability.

## Three different tests

1. **Preserve every option.** Let $C\subseteq T\times X$ consist of the operator and datum pairs still possible under STE. Let $M(t,x)=\{a:R(t,x,a)\}$. A joint reading preserves all menus exactly when its partition refines the menu kernel. On a full table, separate readings have a coarsest preserving pair. Identify two tasks if all their menu rows agree, and two data if all their columns agree. OD.09–20 prove the order and cost statements. OD.21–27 track composition. OD.28–31 show how holes in support can destroy a greatest pair.
2. **Choose one valid option.** On each occupied rectangle of the two partitions intersect all supported menus. A nonempty intersection suffices. A decoder can choose a different action on each rectangle. OD.32–36 test when there is one pair coarser than every other sufficient pair. This is stronger than the existence of some sufficient pair.
3. **Implement the outcome locally.** With additive rational contributions, prescribe a number on every supported edge. OD.37–40 show its incidence class is zero exactly when it is a sum of a row and a column contribution on the realized vertices. For general menus or a different action law the same criterion has no automatic force.

## One theorem joining the three subjects

[OD.43, local_cost_iff](../../lean/Ste/Operational/TaskOutcome.lean) uses a finite, inhabited full table, a strictly positive joint law μ, a rational target c, and an entropy budget b. Let $P_c,Q_c$ be the row and column partitions for its singleton menus. Then

$$\begin{aligned}
&\exists P,Q,\ u,v\text{ constant on their respective blocks},\\
&\quad c(t,x)=u(t)+v(x)\text{ everywhere},\quad H_\mu(P,Q)\le b\\
&\Longleftrightarrow\quad [c]=0\text{ in incidence }H^1\quad\text{and}\quad H_\mu(P_c,Q_c)\le b.
\end{aligned}$$

The class detects the obstruction for this action law. When it vanishes, equality of two rows forces equality of their contributions by cancellation against any fixed column. This is where full support matters. The minimum is the **joint entropy in nats of the two labels**, allowing statistical dependence. A sum of transmission rates, a worst-case bit count and the cost of one common action for arbitrary menus each require their own theorem. The entropy class in [Vigneaux](Vigneaux.md) lives in a different complex.

## Local sufficiency and finite failure

For each task t, collect tasks s for which one policy, seeing the datum exactly, can handle both t and s on C. Call this set L(t). Define D(x) symmetrically using policies seeing the task exactly. Assume an inhabited action space and at least one allowed action at every supported pair.

- [OD.34, greatest_safe_iff](../../lean/Ste/Operational/TaskFrontier.lean) says the coarsest sufficient pair exists exactly when, for every t and x, the supported part of $L(t)\times D(x)$ admits one common action. Check centers even when the center itself is absent.
- [OD.36, finite_obstruction](../../lean/Ste/Operational/TaskWitness.lean) assumes a compact action space and closed menus. Failure is equivalent to a finite $D_0\subseteq C$ for which every intermediate support $D_0\subseteq E\subseteq C$ still fails, with the same ambient types and relation. Compactness extracts a finite subfamily with empty intersection. Restricting support preserves compatibility of the retained pairs. Enlarging support beyond C can change compatibility.
- [OD.01–08](OrderedKnowledge.md) compare provisional evidence and rough sets. Compactness there concerns worlds that invalidate a fixed action. OD.36 uses compactness of the actions themselves.

A witness to this failure rules out a universal coarsening. A fooling set in its usual rectangle setting instead gives a lower bound on the number of distinctions. Neither asserts that local knowledge is impossible.

## Compression and the information price

[OD.52–53 and OD.55](../../lean/Ste/Operational/Compressed.lean) implement a two-stage test on occupied edges. The target first has to descend to the pair of messages. After descent its rational class must vanish. Identifying the endpoints of a four-edge path preserves every joint distinction and creates a square with nonzero class. [OD.54](../../lean/Ste/Operational/CompressedCost.lean) proves attainment of the least joint entropy over any feasible family of message pairs on finite support. The same module treats a single unrestricted decoder, whose additional cost is the minimum conditional entropy of a valid action given the retained statistic. See [the two triangles and the local optimum theorem](Reading43.md).

## Next experiments

| Cards | Lead | Falsifiable question |
|---|---|---|
| OD.45–48 | Sol | When do James’s two predictive statistics preserve actions? Start with independent inputs and the first target above. |
| OD.49–51 | Terra | Does an invariant cover give a sufficient finite partition for one step? |
| OD.56–60 | Terra | Characterize incomparable maximal pairs and support changes. Verify the triadic and Chu translations explicitly. |
| OD.61–63 | Sol and Luna | Compare perfect expected success, local constancy and finite cover extraction. |

[Discussion](Discussion.md) · [Proof files and audit](AuditOperators.lean) · [Signatures and axioms](declarations-Operators.txt). These are research notes. Source comparisons and review remain open.
