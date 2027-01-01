# Extremal posterior distributions

[ODDS](../../README.md) · [Project directory](../README.md) · [Claims and grades](../../STATUS.md) · [Publication record](../../HISTORY.md)

**How much disagreement can a common prior support?**

Fix the prior, the number of observers and a measure of dispersion. Maximise expected dispersion over choices of the probability space and the observers’ information. A second question concerns the size and shape of a model realising an extremum.

## [Maximal polarization of odd populations](odd.pdf)

All reports are conditional probabilities of the same event with prior p. We vary the probability space and the information available to each person. For n = 2m + 1 ≥ 5 write q = min(p, 1 − p). The largest expected population variance equals p(1 − p)/4 precisely at q = 0, at q = k/[n((m−1)k + 1)] for positive integers k, and on the interval from 1/[n(m−1)] to 1/2. Every equality case has a finite model.

For five agents the isolated values are 1/10, 2/15, 3/20, 4/25, … . They converge to 1/5. Every q between 1/5 and 1/2 admits equality, but at 1/8 the maximum is strictly smaller than the upper bound.

Cichomski proved the general upper bound. Arieli and Babichenko posed the odd-population question. The article distinguishes earlier calibration and daisy constructions from the arithmetic obstruction, the full set of equality priors and the sharp formulas proved here.

For odd n ≥ 5 the maximum in the gaps between consecutive isolated equality priors is strictly below the bound. The paper leaves its precise value there open. All maxima range over information structures at a fixed prior. The probability space may vary.

The three main theorems are certified in Lean. An independent build checked all 41 component modules and the axiom lists of 246 public declarations. Each uses only propositional extensionality, classical choice and quotient soundness. A separate AI reviewer checked the paper and the scope of its statements.

[Read the paper](odd.pdf) · [LaTeX source](odd.tex) · [Reproduction guide](replay.md)

## Models at a fixed prior

Can one find an extremal law on a finite space? Track the number of atoms separately from the number of distinct reported values. Compare extremal laws before and after the names of the observers are forgotten.

## Bounds for an odd number of observers

Identify priors that attain a common variance bound. In the intervals between them, compare the deficit near an endpoint with its behaviour across an entire interval.

## Three reports

Compare the sum of pairwise distances with the population variance. For each objective ask which priors and which joint laws give equality. The answer for one objective need not transfer to the other.

## Pairwise disagreement

Start from an exponent and a number of observers. What does simultaneous calibration allow when all pairwise distances enter the objective? Random relabelling preserves the common model.

## What to check

For each proposed extremiser, exhibit a joint law and check conditional calibration for each reported value. Prove the bound for arbitrary information structures before restricting the search to finite models.
