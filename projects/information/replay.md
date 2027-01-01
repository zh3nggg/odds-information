# Maximal polarization of odd populations

The [article](odd.tex) studies the expected **population variance** of conditional probabilities of a common event. The denominator in the variance is the number of agents. The prior is fixed and one can choose the probability space and all information fields.

## Replay the Lean proofs

Use a fresh copy of the [Lean project](../../lean/) and [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/). Run the commands from the repository root. The toolchain file pins [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1). The manifest pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and all of its declared dependencies.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

The [mathlib cache command](https://github.com/leanprover-community/mathlib4#installation) is optional and saves rebuilding mathlib locally. The default library target imports the full proof through [Odds.lean](../../lean/Odds.lean). [Check.lean](../../lean/Check.lean) asks Lean to print the axioms of each of the 246 named public theorems and lemmas in the 41 component files. An acceptable report for each declaration uses only a subset of `propext`, `Classical.choice` and `Quot.sound`. A successful build alone does not check this condition.

## Correspondence with the article

| Result | Lean declarations and source |
|---|---|
| Probability model and normalization | [Belief.Odd.variance, reports, objective, upper_iff](../../lean/Odds/Odd/Variance.lean), [Belief.Odd.possible](../../lean/Odds/Odd/Boundary.lean) |
| Calibration from continuous tests | [Belief.Odd.conditional_of_continuous_tests](../../lean/Odds/OddAdd/Tests.lean) |
| Compactness and existence of a maximum | [Belief.Odd.Panel.compact_good and realize](../../lean/Odds/OddAdd/Panel.lean), [Belief.Odd.Panel.represent, Belief.Odd.compact_possible and exists_greatest](../../lean/Odds/OddAdd/Compact.lean) |
| Arithmetic necessity | [Belief.Odd.spread](../../lean/Odds/Odd/Pass.lean), [Belief.Odd.quantized and forced_total](../../lean/Odds/Odd/Force.lean), [Belief.Odd.necessary](../../lean/Odds/Odd/Necessary.lean) |
| Finite equality models | [Belief.Odd.isolated_success](../../lean/Odds/Odd/Discrete.lean), [four_rows](../../lean/Odds/Odd/Large.lean), [quarter_rows](../../lean/Odds/Odd/Quarter.lean), [sufficient](../../lean/Odds/Odd/Continuous.lean), [realised](../../lean/Odds/Odd/Realize.lean) |
| Theorem 1 | [Belief.Odd.classification, finite_iff, finite_witness](../../lean/Odds/Odd/Boundary.lean), [Belief.Odd.supremum_classification and strict_supremum](../../lean/Odds/OddAdd/Compact.lean) |
| Theorem 2 | [Belief.Tail.maximum](../../lean/Odds/Tail/Sharp.lean), [attained](../../lean/Odds/Tail/Attain.lean), [true_side](../../lean/Odds/Tail/Ranks.lean), [transfer](../../lean/Odds/Tail/Law.lean) |
| Theorem 3 | [Belief.Odd.triple_maximum and triple_classification](../../lean/Odds/OddAdd/Statements.lean), [Belief.Polar.maximum](../../lean/Odds/Variance/Sharp.lean), [attained](../../lean/Odds/Variance/Witness.lean), [certified](../../lean/Odds/Variance/Certificate.lean) |

To inspect the statements directly, save the following as `Read.lean` inside the Lean project and run `lake env lean Read.lean`.

```lean
import Odds

#print Belief.Odd.possible
#print Belief.Odd.FiniteAttains
#print Belief.Odd.eligible
#print Belief.Odd.variance
#print Belief.Odd.objective
#check Belief.Odd.exists_greatest
#check Belief.Odd.classification
#check Belief.Odd.finite_iff
#check Belief.Odd.supremum_classification
#check Belief.Odd.strict_supremum
#check Belief.Tail.maximum
#check Belief.Odd.triple_maximum
#check Belief.Odd.triple_classification
```

## Scope

- Every report is a mathlib conditional expectation of the same event, with respect to a sub-$\sigma$-field. No assumptions of independence, identical distributions or finite signals are needed for the bounds.
- The attainable set ranges over sample spaces in Lean's first type universe, including the canonical compact panel. The separate bounds on a given probability space are universe-polymorphic.
- The equality models of Theorem 1 are finite, with real weights. A prescribed atomic probability space can impose additional feasibility restrictions.
- Theorem 1 excludes equality for the supremum at each prior outside the displayed set. Theorem 2 computes its value only through the smallest positive equality point. For populations of at least five agents, the values between successive isolated points are outside the article's scope.
- The Lean theorems prove the mathematical results directly. Related-work comparisons, historical attribution, and the agreement of the prose with formal statements require separate review.

## Typesetting

The manuscript is a single LaTeX source with an embedded bibliography. Run `tectonic odd.tex` or run `pdflatex odd.tex` twice, from the directory containing the article. The PDF is for reading. The formal proofs do not use the PDF or any external numerical data.
