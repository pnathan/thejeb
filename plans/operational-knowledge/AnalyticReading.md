# Vigneaux's binary equation · analytic proof packet

[Source R53](../../sources/operational-knowledge/bennequin2020functional/source.json) · [Vigneaux proof plan](Vigneaux.md) · [V.22 finite reduction](../../lean/Ste/Operational/Literature/R21/Binary.lean)

The accessible **published original** is Daniel Bennequin and Juan Pablo Vigneaux, “A functional equation related to generalized entropies and the modular group,” *Aequationes Mathematicae* 94(6) (2020), 1201–1212, [DOI 10.1007/s00010-020-00717-2](https://doi.org/10.1007/s00010-020-00717-2), online 2 March 2020, CC BY 4.0. The 12-page PDF is retained privately as `/workspace/scratch/operational-knowledge-sources/bennequin2020functional/original.pdf`; SHA-256 `43e2c40571b46d18cba5d23119b7600a2b3f8530fc6b2024f3c3c79e232f6800`. Equation and Theorems 1.1–1.3 were checked against displayed PDF pp. 1, 3–4. Independent review remains pending.

## Exact statement and boundaries

Equation (1.1), p. 1201 (PDF 1), is **exactly** R21 Eq. (61), with a positive parameter `α`. For `α=1` it is

`u(1-x) + (1-x) u(y/(1-x)) = u(y) + (1-y) u((1-x-y)/(1-y))`.

Theorem 1.1, p. 1203 (PDF 3), assumes a **measurable** `u : [0,1] → ℝ`, the equation for every `x,y ∈ [0,1)` with `x+y ≤ 1`, and `α>0`. The boundary segments `x=0`, `y=0`, and `x+y=1` are included when both denominators are nonzero; `(1,0)` and `(0,1)` are not evaluation points of the equation. It concludes `u(t)=λ sα(t)` on the **entire closed interval**. At `α=1`, `s₁(t)=-t log₂ t-(1-t) log₂(1-t)` with `0 log₂ 0=0`. Passing to natural logarithms rescales `λ` by a nonzero constant.

Neither symmetry nor `u(0)=u(1)=0` is a hypothesis of Theorem 1.1: endpoints follow by using the two zero-coordinate edges with a positive other coordinate. Section 4, Theorem 1.3, proves rational-point symmetry without a regularity assumption. Theorem 1.2 gives interior smoothness for measurable solutions; this plus rational density proves interior symmetry, with the separately derived endpoint values handling the ends. Only **then** does source Eq. (1.1) reduce to its ordinary fundamental equation (1.12). Do not silently assume symmetry to substitute an ordinary FEITH theorem earlier.

Our `R21.Binary.Eq60` expresses the α=1 two-function equation on `x,y>0`, `x+y≤1`. `binary_swap` uses the `x+y=1` edge and both profiles' vanishing endpoints to prove reflection; `binary_reduce` supplies `Eq61` on exactly the above closed triangular domain. The profiles in Lean are `ℝ → ℝ`, but their off-interval values are irrelevant. For an analytic theorem it is enough to require Borel measurability of the restriction `fun t : Set.Icc (0:ℝ) 1 => u t`, a clearly stated sufficient regularity; translating exactly the source's use of “measurable” requires choosing and documenting its completed-versus-Borel convention. No global measurability outside `[0,1]` follows from V.22 or is needed in the source.

## Source proof route and its gap

- The source's Theorem 1.2, p. 1203 and §3, pp. 1205–1206, claims that measurable solutions are `C∞` on `(0,1)`. The printed proof **cites Lemma 3 of Kannappan–Ng (1973)** for local boundedness, hence local integrability. It then integrates in an auxiliary variable over a compact subinterval to obtain Eq. (3.1), proves continuity, differentiates, and bootstraps. The source says the cited argument extends from `α=1` to general positive α. The original 1973 PDF is currently blocked (AMS returned HTTP 403). This is a precise remaining proof obligation, not an excuse to introduce local boundedness as an axiom.
- The source's Theorem 1.3, p. 1204 and §4, pp. 1206–1211, assumes **no measurability**. It sets `h(t)=u(t)-u(1-t)`, obtains `h(0)=h(1)=h(1/2)=0`, and derives Eqs. (4.3)–(4.4) from equal-variable substitutions. The proof extends `h` periodically, uses two fractional-linear transformations, proves their matrices generate the modular group, and uses rational orbits while avoiding zero and infinity. The resulting vanishing of `h` on rational points yields rational symmetry. A different finite/Euclidean-descent proof is acceptable if fully proved and checked; the source's group machinery is not assumed available in Mathlib.
- The paper describes the solution of ordinary FEITH, Eq. (1.12), separately: it cites Kannappan–Ng for measurable solutions `A s₁(x)+B x`; symmetry eliminates `B`. The accessible 1958 primary source by Helge Tverberg, *A New Derivation of the Information Function*, *Math. Scand.* 6, 297–298, [DOI 10.7146/math.scand.a-10555](https://doi.org/10.7146/math.scand.a-10555), is a two-page scanned publisher PDF, privately stored at `/workspace/scratch/operational-knowledge-sources/tverberg1958new/original.pdf`, SHA-256 `c7d9b4d5316064d080b5ce0bd3816ec908c10587f0ce695ef8d684394e318e40`. Its theorem assumes symmetry and grouping for a family `H` on finite simplices and **Lebesgue integrability on all of `[0,1]`** of its binary slice. Page 298 derives ordinary FEITH, integrates it, differentiates twice and solves an ODE. This is a useful primary proof strategy, not a direct application to V.22: the paper's `H` setup and global integrability must be supplied or its functional-equation calculation reproved separately. Smoothness or local integrability on `(0,1)` alone does not ensure integrability at the endpoints.

## Proposed V.24 decomposition

These are proposed subcards, not new axioms or claims of completed Lean work.

| Proposed step | Precise target and boundary |
|---|---|
| V.24a | Restrict the `ℝ → ℝ` profile to the measurable subtype `[0,1]`; prove every Eq. (61) argument lies there. Record the two denominator inequalities and the log-base scaling. |
| V.24b | Obtain `u(0)=u(1)=0` from Eq. (61) itself when useful; alternatively reuse the two-source endpoint premises in V.22. Check the two excluded corners separately. |
| V.24c | For `h(t)=u(t)-u(1-t)`, prove antisymmetry and source Eqs. (4.3)–(4.4) for `α=1`, including `h(1/2)=0`, with all divisions justified. |
| V.24d | Prove rational symmetry from those relations by a terminating rational descent or the source's periodic modular-group route. Do not infer it by swapping `x,y` or from the two-profile reflection alone. |
| V.24e | Prove that a measurable Eq. (61) solution is locally bounded on `(0,1)`. This is the **unrecovered Kannappan–Ng Lemma 3** input to §3, not currently available as a checked Lean fact. Isolate the measurable-set argument and its nonempty choices. |
| V.24f | Derive local integrability and justify the auxiliary-interval integration and substitutions in source Eq. (3.1). Prove continuity and enough differentiability on compact subintervals; endpoints are excluded. |
| V.24g | Combine rational symmetry with continuity and endpoint values to get closed-interval symmetry; rewrite Eq. (61) as the standard FEITH, proving each complement identity. |
| V.24h | Prove ordinary FEITH uniqueness under the exact regularity available. If using Tverberg's integration on `[0,1]`, first prove global integrability of the solution or explicitly strengthen the theorem; local smoothness does not supply it. Alternatively formalize the measurable standard-equation result from a verified proof. |
| V.24i | Reconcile base-2 and natural-log normalizations, `0 log 0`, and both endpoints. Combine the result with V.22's two-profile reflection to discharge V.25. Audit dependencies and axioms. |

An independent original theorem statement is now available even though the specific 1973 paper remains inaccessible. R53 itself is not wholly independent of that paper's proof chain. None of R53, Tverberg, or a secondary survey becomes a new Lean axiom; V.24 and the full R21 cohomology classification remain open.
