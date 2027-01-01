import Odds.OddAdd.Tests
import Mathlib.Topology.Order.ProjIcc

/-!
The joint law of the event and the forecasts lives in a compact metric
space. Calibration is a closed constraint when written with continuous
tests. The image of this closed set is exactly the set of attainable
expected population variances, for every panel size.
-/
noncomputable section
namespace Belief.Odd
open MeasureTheory
open scoped MeasureTheory

abbrev Panel (n : ℕ) := Bool × (Fin n → Set.Icc (0:ℝ) 1)

namespace Panel
variable {n : ℕ} {p : ℝ} {ν : ProbabilityMeasure (Panel n)}

def state (x : Panel n) : ℝ := if x.1 then 1 else 0
def obs (x : Panel n) (i : Fin n) : ℝ := x.2 i
def loss (x : Panel n) : ℝ := variance (obs x)
def good (p : ℝ) (ν : ProbabilityMeasure (Panel n)) : Prop :=
  (∫ x, state x ∂(ν : Measure (Panel n)))=p ∧
  ∀ (i : Fin n) (g : C(ℝ,ℝ)), (∫ x, g (obs x i)*(obs x i-state x) ∂(ν : Measure (Panel n)))=0

lemma state_cont : Continuous (state (n := n)) :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
    continuous_fst

lemma obs_cont : Continuous (obs (n := n)) := by
  unfold obs
  fun_prop

lemma loss_cont : Continuous (loss (n := n)) := variance_cont.comp obs_cont

lemma test_cont (i : Fin n) (g : C(ℝ,ℝ)) :
    Continuous (fun x : Panel n => g (obs x i)*(obs x i-state x)) := by
  have hx : Continuous (fun x : Panel n => obs x i) := (continuous_apply i).comp obs_cont
  exact (g.continuous.comp hx).mul (hx.sub state_cont)

lemma expected_cont {f : Panel n → ℝ} (hf : Continuous f) :
    Continuous (fun ν : ProbabilityMeasure (Panel n) => ∫ x, f x ∂(ν : Measure (Panel n))) :=
  ProbabilityMeasure.continuous_integral_of_compactSpace (⟨f,hf⟩ : C(Panel n,ℝ))

lemma compact_good (n : ℕ) (p : ℝ) :
    IsCompact {ν : ProbabilityMeasure (Panel n) | good p ν} := by
  apply IsClosed.isCompact
  unfold good
  rw [Set.ofPred_and]
  refine (isClosed_eq (expected_cont state_cont) continuous_const).inter ?_
  simp only [← Set.iInter_ofPred]
  exact isClosed_iInter fun i => isClosed_iInter fun g =>
    isClosed_eq (expected_cont (test_cont i g)) continuous_const

lemma realize (h : good p ν) : (∫ x, loss x ∂(ν : Measure (Panel n))) ∈ possible n p := by
  let E := {x : Panel n | x.1=true}
  let info (i : Fin n) := MeasurableSpace.comap (fun x : Panel n => obs x i) inferInstance
  have he : MeasurableSet E := measurable_fst (measurableSet_singleton true)
  have he' : bit E=state := by
    funext x
    simp [bit, E, Set.indicator, state]
  have hx (i : Fin n) : Continuous (fun x : Panel n => obs x i) := (continuous_apply i).comp obs_cont
  have hprior : (ν : Measure (Panel n)).real E=p :=
    (bit_mean (μ := (ν : Measure (Panel n))) he).symm.trans (by rw [he']; exact h.1)
  refine ⟨Panel n,inferInstance,ν,E,info,inferInstance,he,hprior,fun i => (hx i).measurable.comap_le,?_⟩
  rw [he']
  have hc : ∀ᵐ x ∂(ν : Measure (Panel n)), ∀ i, obs x i=reports ν state info x i :=
    Filter.eventually_all.mpr fun i => conditional_of_continuous_tests (hx i) state_cont
      (fun x => (x.2 i).2.1) (fun x => by unfold state; split <;> norm_num)
      (fun g hg => h.2 i ⟨g,hg⟩)
  apply integral_congr_ae
  filter_upwards [hc] with x hx'
  exact congrArg variance (funext hx').symm

end Panel
end Belief.Odd
