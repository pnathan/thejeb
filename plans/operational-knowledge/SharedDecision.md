# Conjecture · What is one shared decision worth?

**Open.** [Lean specification](../../lean/Ste/Operational/SharedDecision.lean) · [Checked upper bound](declarations-Shared.txt) · [Finite tests](shared_test.py) · [Existing decision results](DecisionSufficiency.md)

Suppose the same two actions are available in many contexts. The decision maker knows the context. The reward for each possible outcome has to be fixed once for all contexts. How much of the information discarded by a coarser reading can one such task detect?

## Model and quantifiers

Take a strictly positive probability law on a finite feasible set of worlds. Use Shannon partitions $P,Q$ and let $C=P\sqcup Q$ be the greatest common deterministic reading. Each component $c$ has one copy of each outcome name $b$ in a common alphabet $B$ of size $n$. Equivalently, the second observation is $(c,b)$. Only the possible worlds have to carry positive mass. Joint cells may be missing.

For a first observation $a$ with label $c$, let $p_a$ be the distribution of $b$ given $a$ and $q_c$ its distribution given $c$. Write

$$D=H(P)+H(Q)-H(P\sqcap Q)-H(C)=I(P;Q\mid C),$$

in nats. The operator $T$ sends a payoff vector $h$ to the change in conditional mean,

$$(Th)(a)=\sum_b (p_a(b)-q_c(b))h(b).$$

Let $E$ be the span of the row vectors $p_a-q_c$ and $r=\dim E$. The rank counts independent directions of predictive change. It need not equal the dimension of incidence cohomology.

A task is two functions $f_0,f_1:B\to[0,1]$. The payoff of an action depends only on its outcome name. A policy can still choose different actions in different contexts. For this one task the value of the extra distinctions is

$$G(f)=\mathbb E_a\max_i\langle p_a,f_i\rangle-
\mathbb E_c\max_i\langle q_c,f_i\rangle,\qquad
G_2=\sup_{f_0,f_1}G(f).$$

In Lean, `Model.gain` takes a particular finer policy and subtracts the value of an optimal common policy. The lower bound quantifies existentially over the finer policy and the upper bound universally. This avoids a formal dependence on attainment of the supremum over real payoff tables.

## Proposed statement

Assume $r>0$, $D>0$ and the following two balance conditions.

1. For every context and name, $1/(2n)\le q_c(b)\le 2/n$.
2. For every $v\in E$ and every name $b$, $n v_b^2\le 2r\sum_j v_j^2$. This excludes a small-dimensional space concentrated on a few exceptional names.

**Detection.** There is an absolute constant $c_0>0$, independent of all cardinalities, probabilities and ranks, such that

$$G_2\ge c_0 D/\sqrt r.$$

**Sharpness.** There is an absolute $K>0$ such that for every integer $r\ge1$ and every $\varepsilon>0$ some model satisfying both balance conditions has that rank, $0<D<\varepsilon$, and

$$G_2\le K D/\sqrt r.$$

The lower bound is universal over the balanced models. The matching upper bound asks for examples only. In particular this does **not** predict that every model has value proportional to $D/\sqrt r$. The existing Lean upper bound is $G_2\le\sqrt{D/2}$ and needs neither balance condition. The names `detection`, `sharpness` and `conjecture` define propositions. None is registered as a theorem or an axiom.

## Why this belongs to the STE and Shannon question

[The checked zero test](../../lean/Ste/Operational/Literature/R47/Sufficiency.lean) identifies $D=0$ with full support among compatible outcomes and a zero log-mass class on the incidence graph. Its two-action witness allows rewards on the entire $Q$ outcome, including its component. The conjecture asks for a quantitative witness after imposing the same rewards on all copies of a name. Thus it relates the entropy defect of the Shannon square, the rank of a conditional expectation difference and the action family the task designer can actually deploy.

This is a specific model of overlapping outcome names. It does not handle arbitrary covers, and it does not identify the incidence class with the Vigneaux entropy class. [R51](DecisionSufficiency.md#4-why-the-order-on-noisy-readings-matters) warns against extending binary comparisons to unrelated channels. No priority claim is made.

## First attempts to falsify it

**A family for sharpness.** Use $B=\{-1,1\}^r$ and contexts $(j,t)$ of equal weight. Choose an even $m\ge4$, $h=1/(2m)$, and let $t$ run through the midpoints of the $m$ equal subintervals of $[-1/4,1/4]$. The first reading also reveals a fair sign $s$. Try the laws

$$q_{j,t}(b)=2^{-r}(1+t b_j),\qquad
p_{j,t,s}(b)=2^{-r}(1+(t+s h)b_j).$$

The candidate test has reward difference equal to the sign of the sum of the coordinates, with zero at a tie. [The script](shared_test.py) checks the probability tables and candidate reward with rational arithmetic. Entropy is numerical. Selected runs with $m=8$ follow.

| Rank | Defect in nats | Candidate gain | Candidate gain times $\sqrt r/D$ |
|---:|---:|---:|---:|
| 1 | 0.00199614 | 0.00390625 | 1.957 |
| 2 | 0.00199614 | 0.00195313 | 1.383 |
| 4 | 0.00199614 | 0.00146484 | 1.468 |
| 8 | 0.00199614 | 0.00106812 | 1.513 |

These are values of one test. They do not certify a maximum. To attack the proposed example, search for a pair of rewards whose normalized gain grows with $r$ or $m$. To refute detection, one needs a sequence of balanced models with a certified **upper** bound on the best normalized gain tending to zero. A poor choice of test is insufficient.

## What a single shared threshold can already detect

**Lean checked.** Fix any score $h:B\to[0,1]$. Write $U(a)=\langle p_a,h\rangle$ and $V(a)=\langle q_c,h\rangle$. Compare the score with a sure payoff $t$ in every component. The gain $G_t$ is piecewise affine with knots among the values of $U$ and $V$. Its exact trapezoidal average on $[0,1]$ is

$$\frac{1}{2}\mathbb E_a[(U(a)-V(a))^2].$$

The [quadrature proof](../../lean/Ste/Operational/SharedDecision/Quadrature.lean) splits at each knot and evaluates $\max(x,t)$ on the resulting intervals. The [threshold proof](../../lean/Ste/Operational/SharedDecision/Threshold.lean) uses calibration to cancel the cross term. At least one knot or endpoint attains the average or better.

**Qualitative detection.** If $D>0$, some single name $b$ and some single threshold $t$ give positive gain for the task “bet on $b$ or take $t$”. Each name singles out one outcome within a component. Other copies contribute zero mass there. If every such indicator had zero prediction change, the joint and conditional product tables would agree. Thus [shared binary sufficiency](../../lean/Ste/Operational/SharedDecision/Detection.lean) is equivalent to $D=0$, equivalently full compatible support and vanishing log-mass class. No balance hypothesis is needed. The size of this witness relative to $D/\sqrt r$ remains open.

[R52 comparison](SharedReading.md) · [Checked statements and axioms](declarations-Thresholds.txt) · [Transpose and row span](../../lean/Ste/Operational/SharedDecision/Transpose.lean) · [Optimal gain](../../lean/Ste/Operational/SharedDecision/Binary.lean)

## Lean proof packets outside the 498-card queue

| ID | Obligation | Depends on |
|---|---|---|
| SD1 | Identify the formal row span with the image rank of the transpose of $T$. | Model definitions |
| SD2 | Express binary gain as half the change in the expected absolute conditional payoff difference. | BinaryValue |
| SD3 | For a fixed score integrate the gain over sure-payoff thresholds. Compare the resulting quantity with the squared prediction change. | SD2 |
| SD4 | Test the balance hypotheses on a bounded random direction in the row span. Seek a lower bound for the probability of a large projection and control of the common prediction. | SD1 |
| SD5 | Localize the threshold calculation to an interval of width proportional to $1/\sqrt r$. Treat large and small shifts separately. | SD3, SD4 |
| SD6 | Compare each row divergence with $\log(1+2n\lVert p_a-q_c\rVert_2^2)$ and either prove detection or exhibit the failed inequality. | SD5 |
| SD7 | Construct the sign family on a finite carrier. Verify support, components, balance and rank. | SD1 |
| SD8 | For any two rewards in the sign family, reduce the gain along one axis to a sum of triangular functions over the midpoint grid. Bound it uniformly in the intercept. | SD2, SD7 |
| SD9 | Sum the axis bounds by orthogonality. Compare the result with the entropy lower bound, and check $D$ tends to zero with $h$. | SD8, row_pinsker |
| SD10 | Audit the two quantified propositions separately. Revise or abandon the conjecture if a counterexample survives Lean. | SD6, SD9 |

SD1–3 are checked in Lean. Next test the projection estimate in SD4 and the example family in SD7 independently. These packets are tracked separately from the 498 cards.
