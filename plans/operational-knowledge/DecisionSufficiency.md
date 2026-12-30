# Which distinctions can a decision safely discard?

[Lean audit](AuditSufficiency.lean) · [Types and axioms](declarations-Sufficiency.txt) · [Channel comparison](AuditChannels.lean) · [Theorem graph](../../tools/theorems/README.md)

## 1. An exact test on the Shannon lattice

Start with a finite set of feasible worlds and a law assigning positive probability to each. Let $P$ be what a decision maker observes and $Q$ the outcome that determines the reward. Each is a partition. In the project's refinement order, $P\sqcap Q$ is the joint reading and $C=P\sqcup Q$ is the most informative label computable from either reading.

An action $i$ pays $f_i(b)$ when $Q=b$. A policy sees a label and picks one action. We ask whether, for every payoff table on a finite nonempty menu, **one policy using only $C$ can match or beat every policy using $P$ in expected payoff**. The policy may depend on the payoff table. The theorem holds at a fixed law.

Using natural logarithms, define the Shannon lattice defect

$$D=H(P)+H(Q)-H(P\sqcap Q)-H(C).$$

The following conditions are equivalent in Lean.

| Test | Precise condition | Lean entry point |
|---|---|---|
| All finite menus | The comparison above holds for arbitrary real rewards. | [finiteSufficient_iff_binary](../../lean/Ste/Operational/Literature/R47/Sufficiency.lean) |
| Two actions | It holds for every pair of payoffs in $[0,1]$. | [binarySufficient_iff_entropy](../../lean/Ste/Operational/Literature/R47/BinaryValue.lean) |
| Shannon entropy | The lattice inequality is tight, $D=0$. | [entropy_slack](../../lean/Ste/Operational/Entropy.lean) |
| Prediction operators | Conditional means given $P$ and given $C$ agree for every real function of $Q$. | [predict_eq_iff_info](../../lean/Ste/Operational/Literature/R47/Prediction.lean) |
| Incidence cohomology | Every pair in the same component is occupied and the log-mass class vanishes. | [finiteSufficient_iff_class](../../lean/Ste/Operational/Literature/R47/Sufficiency.lean) |

The support condition concerns *pairs* of outcomes. The cohomology condition concerns the weights on occupied edges of the bipartite incidence graph. It is the specific real class that must vanish. The whole first cohomology space can have positive dimension.

**Why two actions suffice here.** Suppose an observation $a$ changes the distribution of $Q$ relative to its common label. Bet on the event consisting of outcomes whose probability increased. Compare this bet with a sure payoff midway between its two predicted values. The common label strictly prefers the sure payoff, and the finer observation strictly prefers the bet. A policy can use the common optimum everywhere except at $a$. This one policy beats *every* common policy, including ones chosen after seeing the bet. The proof gives a gain of at least $m_a t_a/2$, with $m_a$ the probability of $a$ and $t_a$ the discrepancy below. See [two_action_reversal](../../lean/Ste/Operational/Literature/R47/Reversal.lean) and [binary_gain_witness](../../lean/Ste/Operational/Literature/R47/BinaryValue.lean).

## 2. The local threshold and the cost of getting it wrong

For one observed outcome $a$, set

$$t_a=\tfrac12\sum_b |\Pr(Q=b\mid P=a)-\Pr(Q=b\mid C=C(a))|.$$

[Variation](../../lean/Ste/Operational/Literature/R47/Variation.lean) proves that $t_a$ is the **least uniform tolerance** for prediction at $a$ over all payoffs in $[0,1]$. One binary indicator attains it. This is an exact local statement, even when the rest of the table is very noisy. A fixed task may need a smaller tolerance.

[Stability](../../lean/Ste/Operational/Literature/R47/Stability.lean) assigns each observation its contribution $L_a$ to conditional mutual information. It proves

$$2m_a t_a^2\le L_a, \qquad \sum_a L_a=D=I(P;Q\mid C).$$

The loss of a missing joint cell is its reference mass. The proof includes it in the sum. [Scalar](../../lean/Ste/Operational/Literature/R47/Scalar.lean) proves the scalar inequality used for Pinsker. The convention in [R49](QuantitativeReading.md) has twice our total variation.

For payoffs in $[0,1]$ the [decision and policy bounds](../../lean/Ste/Operational/Literature/R47/Value.lean) give three distinct guarantees.

- **One observation.** If the common winner leads every other action by at least $2t_a$, it remains optimal at $a$, possibly tied. For a margin $\gamma\ge0$, the local budget $2L_a\le m_a\gamma^2$ suffices. Failure of either sufficient test leaves the decision open.
- **A set of observations.** The probability of strict reversals with common margin at least $\gamma>0$ is at most $2D/\gamma^2$. A small global defect can still hide errors on rare outcomes.
- **An entire policy.** The expected advantage of any finer policy over a common policy maximizing the common conditional mean is at most $\sum_a m_a t_a\le\sqrt{D/2}$. Only one prediction error enters the mean bound because the common policy is [calibrated](../../lean/Ste/Operational/Literature/R47/Calibration.lean) when averaged over each label. The Lean identity sums these contributions over all labels.

The operator view is useful even before optimizing a policy. For a fixed unit-range payoff the squared difference between the two predictions, integrated against the law of $P$, is at most $D/2$. The checked theorem `payoff_energy` allows a different payoff at each observation. This controls bounded inputs in a weighted mean-square output metric. A full Hilbert-space norm calculation for R47 remains open.

## 3. Three controls for the STE interpretation

[Sufficiency.lean](../../lean/Ste/Operational/Literature/R47/Sufficiency.lean) checks the following against [the older examples](../../lean/Ste/Operational/WeightedExamples.lean).

| Feasible support | Decision result | Lesson |
|---|---|---|
| Full two-by-two square | Uniform weights suffice. Weights $3/8$ on each diagonal cell and $1/8$ on each other cell fail even for binary menus. | Identical possibilities can carry different predictive information. |
| Three occupied cells forming a path | The log-mass class vanishes for every positive law. Binary sufficiency fails. | Missing compatible pairs matter independently. |
| Two diagonal cells | The common label suffices for every finite menu. Gluing over the observed overlap fails. | The two readings can share information outside the literal intersection of scopes. |

For STE scopes $U,W$, `scope_decision_bridge` identifies pairwise gluing plus vanishing class with finite sufficiency **and** equality of the common label partition with the observation partition of $U\cap W$. It keeps the overlap assumption explicit.

## 4. Why the order on noisy readings matters

[Bertschinger and Rauh, R51](https://arxiv.org/pdf/1401.3146v1) distinguish comparison by all decision problems from comparison by binary decisions. Proposition 9, p. 6, relates the latter to inclusion of zonotopes, the attainable vectors of binary response probabilities across states. Theorem 4, pp. 3–4, gives the classical Blackwell comparison by stochastic postprocessing. Their reference 2 is Blackwell 1953 (R06), whose original PDF is still outstanding. Their reference 1 is the unique information paper already filed as R30.

Our nested pair has a known deterministic map from $P$ to $C$. The next pair does not have that relation. Take three input states. Channel $K$ reveals the state half the time and otherwise gives a shared fourth symbol. Channel $M$ gives a uniformly chosen pair containing the state. Example 18, pp. 8–9, yields the following [channel checks](declarations-Channels.txt).

- [Example.lean](../../lean/Ste/Operational/Literature/R51/Example.lean) constructs a simulator for every randomized binary test of $M$ using $K$. The simulator depends on the test. No single stochastic matrix takes $K$ to $M$.
- [BinaryComparison.lean](../../lean/Ste/Operational/Literature/R51/BinaryComparison.lean) rounds a simulated rule by choosing the better action separately at each output. Every deterministic binary rule for $M$ can therefore be matched or bettered using $K$ at the given prior and rewards.
- Under a uniform prior, give reward one for naming a state different from the true state and zero otherwise. $M$ permits reward one by naming the omitted state. Every deterministic rule for $K$ gets at most $5/6$. This uses an explicit bounded reward in place of the paper's numerical scoring convention.

The source's Proposition 16 and Theorem 19 distinguish binary **input states** from larger state spaces for existence of lattice operations. These geometric theorems remain open here. Example 18 separates decision orders. By itself it does not prove failure of the lattice property.

## Next comparisons

1. Restrict the payoff family to the actual task. Characterize its distinguishing power on each component, including ties and menus that exclude the separating bet.
2. Compare the conditional prediction operator on centered weighted square-integrable functions with R47's normalized joint matrix. Test a rare component where the averaged guarantee is small but the worst local discrepancy is large.
3. Mechanize the general zonotope criterion of R51 Proposition 9 before attempting the no-lattice theorem. Keep input cardinality, action cardinality and output cardinality separate.

These are research notes for the proof queue. Independent source review, the Vigneaux classification and any claim of priority remain open.
