import Odds.Calibration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A common array for finite witnesses and a posterior test lemma. -/
noncomputable section
namespace Belief
open Finset MeasureTheory
open scoped MeasureTheory

abbrev Outcome (ι : Type*) := Option ι × Bool

def truth (ω : Outcome ι) : ℝ := if ω.2 then 1 else 0


section Array
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem truth_binary (ω : Outcome ι) : truth ω = 0 ∨ truth ω = 1 := by
  unfold truth
  split <;> simp

variable [DecidableEq ι] (σ : Equiv.Perm ι)

def row (h : ℝ) (s : Option ι) (i : ι) : ℝ := match s with
  | none => h
  | some j => if j = i then 1-h else if j = σ i then 0 else h

def wager (g : ℝ → ℝ) (x : ℝ) := x * (g x - g (1-x))

theorem sum_row (hs : ∀ i, σ i ≠ i) (h : ℝ) (i : ι) (g : ℝ → ℝ) :
    ∑ j : ι, wager g (row σ h (some j) i) =
    (Fintype.card ι - 2 : ℝ) * wager g h + wager g (1-h) := by
  have term (j : ι) :
      wager g (row σ h (some j) i) =
      wager g h + (if j = i then wager g (1-h) - wager g h else 0) +
        (if j = σ i then -wager g h else 0) := by
    by_cases he : j = i
    · subst j
      simp [row, (hs i).symm]
    by_cases hf : j = σ i
    · simp [row, hf, hs, wager]
    simp [row, he, hf]
  simp_rw [term]
  simp [sum_add_distrib]
  ring

variable [Nonempty ι]

theorem width_active (hs : ∀ i, σ i ≠ i) {h : ℝ} (hp : 0 ≤ h) (hu : h ≤ 1/2) (j : ι) :
    width (row σ h (some j)) = 1 - h := by
  have hj : j ≠ σ.symm j := by
    intro he
    exact hs j ((congrArg σ he).trans (σ.apply_symm_apply j))
  rw [width_endpoints _ (σ.symm j) j]
  · simp [row, hj]
  · intro k
    simp only [row, hj, σ.apply_symm_apply, ite_true, ite_false]
    split_ifs <;> linarith
  · intro k
    simp only [row, ite_true]
    split_ifs <;> linarith

end Array

section FiniteLaw
variable {Ω : Type*} [Fintype Ω] [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def atomicLaw (w : Ω → ℝ) : Measure Ω :=
  Measure.sum (fun ω => ENNReal.ofReal (w ω) • Measure.dirac ω)

omit [MeasurableSingletonClass Ω] in
theorem law_prob {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1) :
    IsProbabilityMeasure (atomicLaw w) := by
  constructor
  simp only [atomicLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), ht, ENNReal.ofReal_one]

theorem law_integral {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1)
    (f : Ω → ℝ) : (∫ ω, f ω ∂(atomicLaw w)) = ∑ ω, w ω * f ω := by
  let _ := law_prob hw ht
  classical
  have hw' (x : Ω) : (atomicLaw w).real {x} = w x := by
    simp [measureReal_def, atomicLaw,
      Set.indicator, ENNReal.toReal_ofReal (hw x)]
  rw [integral_fintype Integrable.of_finite]
  simp only [hw', smul_eq_mul]

/-- Every measurable test of the forecast has zero covariance with its error.
On a finite space this implies the full conditional-expectation identity. -/
theorem posterior_of_test {w a r : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (ht : ∑ ω, w ω = 1)
    (htest : ∀ g : ℝ → ℝ, ∑ ω, w ω * (g (r ω) * (r ω - a ω)) = 0) :
    r =ᵐ[atomicLaw w] (atomicLaw w)[a|MeasurableSpace.comap r inferInstance] := by
  classical
  let _ := law_prob hw ht
  have hm : MeasurableSpace.comap r inferInstance ≤ mΩ := (measurable_of_finite r).comap_le
  have hr : Measurable[MeasurableSpace.comap r inferInstance] r :=
    measurable_iff_comap_le.mpr le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun s _ _ => Integrable.of_finite.integrableOn) ?_ hr.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  rw [← sub_eq_zero, ← integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_indicator (hm _ hs), law_integral hw ht]
  apply Eq.trans _ (htest (t.indicator (fun _ => (1:ℝ))))
  apply sum_congr rfl
  intro ω _
  by_cases he : r ω ∈ t <;> simp [Set.indicator, he]

end FiniteLaw

end Belief
