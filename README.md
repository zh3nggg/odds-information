# ODDS

**O**ptimal **D**isagreement and the **D**esign of **S**ignals

Two people can use the same prior and report different probabilities for the same event. How far apart can the reports be, and how much information is needed to attain that separation?

**[Maximal polarization of odd populations](projects/information/odd.pdf)**

How much can people disagree about one event after seeing different information? Measure disagreement by the expected population variance of their posterior probabilities. For an odd population of at least five, we classify every prior that permits equality in Cichomski’s upper bound. An infinite sequence of isolated priors accumulates at the start of an interval. We also obtain the exact maximum near both endpoints and, for three people, at every prior.

[Results at a glance](#results-at-a-glance) · [Project directory](projects/README.md) · [Claims and grades](STATUS.md) · [Publication record](HISTORY.md) · [Corrections](CORRECTIONS.md)

## Explore the research

<a href="https://zh3nggg.github.io/odds-information/#research/equality"><img src="docs/research.svg" width="49%" alt="Open the three-dimensional research map"></a>
<a href="https://zh3nggg.github.io/odds-information/#lean/Odds.OddAdd.Compact"><img src="docs/lean.svg" width="49%" alt="Trace direct Lean imports"></a>

**[Research map](https://zh3nggg.github.io/odds-information/#research/equality)** · **[Lean dependencies](https://zh3nggg.github.io/odds-information/#lean/Odds.OddAdd.Compact)** · [Text index](https://zh3nggg.github.io/odds-information/#index) · [Offline HTML](https://github.com/zh3nggg/odds-information/raw/refs/heads/main/docs/index.html)

Colour indicates status. Shape identifies recorded AI assistance. Choose a topic to see the argument and its sources. Unnamed points show relationships only. They make no claim to a result or to priority.

## Research projects

| Project | Central question |
|---|---|
| **[Extremal posterior distributions](projects/information/guide.md)** | How much disagreement can a common prior support? |

## Results at a glance

Polarization is the expected population variance of posterior probabilities for a common binary event. Write p for its prior probability and q = min(p, 1 − p). Cichomski’s upper bound is p(1 − p)/4.

| Topic | Result | Grade and source |
|---|---|---|
| Attainment | At every fixed prior, some information structure maximises polarization. | **L** · [Compactness](lean/Odds/OddAdd/Compact.lean#L83-L84) |
| Odd populations | For n = 2m + 1 ≥ 5, equality holds precisely at q = 0, at q = k / [n((m − 1)k + 1)] for positive integers k, and for q ≥ 1 / [n(m − 1)]. | **L** · [Classification](lean/Odds/OddAdd/Compact.lean#L86-L98) |
| Finite signals | Every equality case above can be realised on a finite probability space, including irrational priors in the interval. | **L** · [Construction](lean/Odds/Odd/Boundary.lean#L43-L45) |
| Small priors | For n = 2m + 1 ≥ 5 and q ≤ 1/(mn), the exact shortfall from the upper bound is p(1 − p)(1 − mnq)² / [4n²(1 + mq)²]. | **L** · [Maximum](lean/Odds/Tail/Sharp.lean#L39-L43) |
| Three agents | For q ≤ 1/3 the maximum is (2q/9)(1 − (2q/(1 + q))²). Equality in the upper bound occurs exactly when q = 0 or q ≥ 1/3. | **L** · [Maximum](lean/Odds/OddAdd/Statements.lean#L20-L23) · [Equality](lean/Odds/OddAdd/Statements.lean#L41-L44) |

## Verification

The three main theorems are certified in Lean. An independent build checked all 41 component modules and the axiom lists of 246 public declarations. Each uses only propositional extensionality, classical choice and quotient soundness. A separate AI reviewer checked the paper and the scope of its statements.

| Grade | Meaning |
|---|---|
| **L** | A statement verified by the Lean 4 kernel with mathlib, using only the standard axioms of propositional extensionality, classical choice and quotient soundness. |
| **P** | A complete written proof read by an AI reviewer. The full claim has no machine certificate. |
| **C** | A written argument conditional on the inputs stated in the paper. |

## Check it yourself

Install [elan](https://github.com/leanprover/elan). The manifest pins mathlib. From the repository root run

```bash
cd lean
lake exe cache get
lake build Odds:elabArts
lake env lean -j2 Check.lean
```

The toolchain file pins Lean 4.37.1. The checks cover arbitrary real priors, the equality criterion, finite witnesses and exact maxima in the ranges stated. The formal feasible set uses sample spaces in Lean’s first type universe, including the canonical compact panel. The paper explains the reduction.

[Statements and reproduction guide](projects/information/replay.md)

## How this was made

Author [zh3nggg](https://github.com/zh3nggg) directed this project. GPT (OpenAI) assisted with the mathematical work, verification and writing. A separate AI reviewer examined the arguments. There has been no external human peer review. Please report errors, overlooked references or simpler proofs in the [issue tracker](https://github.com/zh3nggg/odds-information/issues). Changes to released results are recorded in [CORRECTIONS.md](CORRECTIONS.md).

## Licence

Code is available under Apache-2.0. Text and figures are available under CC BY 4.0. See [LICENSE](LICENSE).
