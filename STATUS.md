# Status of every claim

[ODDS](README.md) · [Project directory](projects/README.md) · [Dated source versions](HISTORY.md) · [Corrections](CORRECTIONS.md)

## Maximal polarization of odd populations

[Paper](projects/information/odd.pdf) · [LaTeX source](projects/information/odd.tex) · [Reproduction guide](projects/information/replay.md)

| Claim | Grade | Where |
|---|---|---|
| For any fixed prior the attainable expected population variances have a greatest element. | L | [exists_greatest](lean/Odds/OddAdd/Compact.lean#L83-L84) · [Compactness](projects/information/odd.tex#L158-L177) |
| For n = 2m + 1 ≥ 5, exact classification of equality in the universal bound, with strict inequality elsewhere. | L | [supremum_classification](lean/Odds/OddAdd/Compact.lean#L86-L98) · [Theorem 1](projects/information/odd.tex#L76-L89) |
| Every admissible equality case can be realised on a finite probability space. | L | [finite_iff](lean/Odds/Odd/Boundary.lean#L43-L45) · [Theorem 1](projects/information/odd.tex#L85-L94) |
| For n = 2m + 1 ≥ 5 and q ≤ 1/(mn), exact maximum including the gap below the bound. | L | [Belief.Tail.maximum](lean/Odds/Tail/Sharp.lean#L39-L43) · [Theorem 2](projects/information/odd.tex#L97-L103) |
| For three agents, exact maximum at every prior. | L | [triple_maximum](lean/Odds/OddAdd/Statements.lean#L20-L23) · [Theorem 3](projects/information/odd.tex#L105-L116) |
| For three agents, equality occurs exactly at q = 0 or q ≥ 1/3. | L | [triple_classification](lean/Odds/OddAdd/Statements.lean#L41-L44) · [Theorem 3](projects/information/odd.tex#L113-L116) |

Cichomski proved the general upper bound. Arieli and Babichenko posed the odd-population question. The article distinguishes earlier calibration and daisy constructions from the arithmetic obstruction, the full set of equality priors and the sharp formulas proved here.

For odd n ≥ 5 the maximum in the gaps between consecutive isolated equality priors is strictly below the bound. The paper leaves its precise value there open. All maxima range over information structures at a fixed prior. The probability space may vary.

The three main theorems are certified in Lean. An independent build checked all 41 component modules and the axiom lists of 246 public declarations. Each uses only propositional extensionality, classical choice and quotient soundness. A separate AI reviewer checked the paper and the scope of its statements.

Author [zh3nggg](https://github.com/zh3nggg) directed this project. GPT (OpenAI) assisted with the mathematical work, verification and writing. A separate AI reviewer examined the arguments. There has been no external human peer review.

| Grade | Meaning |
|---|---|
| **L** | A statement verified by the Lean 4 kernel with mathlib, using only the standard axioms of propositional extensionality, classical choice and quotient soundness. |
| **P** | A complete written proof read by an AI reviewer. The full claim has no machine certificate. |
| **C** | A written argument conditional on the inputs stated in the paper. |
