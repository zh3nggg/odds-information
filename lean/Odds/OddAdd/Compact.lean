import Odds.OddAdd.Panel

/-!
The maximum exists at each fixed prior. Therefore the attainment
criterion for odd panels also describes equality for the supremum.
-/
noncomputable section
namespace Belief.Odd
open MeasureTheory
open scoped MeasureTheory

variable {n : ℕ} {p z : ℝ}

namespace Panel

lemma represent (hz : z ∈ possible n p) :
    ∃ ν : ProbabilityMeasure (Panel n), good p ν ∧ (∫ x, loss x ∂(ν : Measure (Panel n)))=z := by
  classical
  obtain ⟨Ω,mΩ,μ,E,info,hμ,hE,rfl,hf,rfl⟩ := hz
  have ha : Integrable (bit E) μ := (integrable_const _).indicator hE
  have hb : ∀ᵐ ω ∂μ, bit E ω=0 ∨ bit E ω=1 := Filter.Eventually.of_forall (bit_values E)
  let r := reports μ (bit E) info
  let f : Ω → Panel n := fun ω =>
    (if ω ∈ E then true else false, fun i => Set.projIcc (0:ℝ) 1 zero_le_one (r ω i))
  have hr : Measurable r := reports_meas hf
  have hm : Measurable f := by
    refine Measurable.prodMk (Measurable.ite hE measurable_const measurable_const)
      (Measurable.of_eval fun i => ?_)
    exact continuous_projIcc.measurable.comp ((measurable_pi_apply i).comp hr)
  have he (ω : Ω) : state (f ω)=bit E ω := by
    by_cases hw : ω ∈ E <;> simp [f,state,bit,Set.indicator,hw]
  have hobs : ∀ᵐ ω ∂μ, obs (f ω)=r ω := by
    filter_upwards [(calibrated hf ha hb).range] with ω hw
    funext i
    change max 0 (min 1 (r ω i)) = r ω i
    rw [min_eq_right (hw i).2,max_eq_right (hw i).1]
  refine ⟨⟨μ.map f,inferInstance⟩,⟨?_,?_⟩,?_⟩
  · change (∫ x, state x ∂μ.map f)=_
    rw [integral_map hm.aemeasurable state_cont.measurable.aestronglyMeasurable]
    simp_rw [he]
    exact bit_mean hE
  · intro i g
    change (∫ x, g (obs x i)*(obs x i-state x) ∂μ.map f)=_
    rw [integral_map hm.aemeasurable (test_cont i g).measurable.aestronglyMeasurable]
    refine Eq.trans (integral_congr_ae ?_) (calibrated_payoff (hf i) ha hb g.continuous).2
    filter_upwards [hobs] with ω hw
    simp only [hw,he]
    rfl
  change (∫ x, loss x ∂μ.map f)=_
  rw [integral_map hm.aemeasurable loss_cont.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hobs] with ω hw
  exact congrArg variance hw

end Panel

theorem compact_possible (n : ℕ) (p : ℝ) : IsCompact (possible n p) := by
  have he : possible n p = (fun ν : ProbabilityMeasure (Panel n) => ∫ x, Panel.loss x ∂(ν : Measure (Panel n))) ''
      {ν | Panel.good p ν} := by
    ext z
    constructor
    · exact Panel.represent
    rintro ⟨ν,hν,rfl⟩
    exact Panel.realize hν
  rw [he]
  exact (Panel.compact_good n p).image (Panel.expected_cont Panel.loss_cont)

lemma possible_nonempty (n : ℕ) (hp : UnitInterval p) : (possible n p).Nonempty := by
  let w (a : Bool) : ℝ := if a then p else 1-p
  have hn (a : Bool) : 0 ≤ w a := by
    cases a
    · exact sub_nonneg.mpr hp.2
    exact hp.1
  have ht : ∑ a, w a=1 := by simp [w]
  let μ := atomicLaw w
  let _ : IsProbabilityMeasure μ := law_prob hn ht
  have hm : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
  have he : μ.real {true}=p := by
    rw [← bit_mean hm,show μ=atomicLaw w from rfl,law_integral hn ht]
    simp [w,bit]
  exact ⟨_, Bool,inferInstance,μ,{true},fun _ => ⊤,inferInstance,hm,he,fun _ => le_top,rfl⟩

theorem exists_greatest (n : ℕ) (hp : UnitInterval p) : ∃ z, IsGreatest (possible n p) z :=
  (compact_possible n p).exists_isGreatest (possible_nonempty n hp)

theorem supremum_classification {m : ℕ} (hn : n=2*m+1) (hm : 2 ≤ m)
    (hp : UnitInterval p) :
    sSup (possible n p)=p*(1-p)/4 ↔ eligible m (min p (1-p)) := by
  obtain ⟨z,hz⟩ := exists_greatest n hp
  rw [hz.csSup_eq,← greatest_iff hn hm]
  exact ⟨fun h => h ▸ hz, fun h => hz.unique h⟩

theorem strict_supremum {m : ℕ} (hn : n=2*m+1) (hm : 2 ≤ m)
    (hp : UnitInterval p) (h : ¬eligible m (min p (1-p))) :
    sSup (possible n p)<p*(1-p)/4 := by
  obtain ⟨z,hz⟩ := exists_greatest n hp
  exact lt_of_le_of_ne (by rw [hz.csSup_eq]; exact universal (by omega) hz.1)
    (mt (supremum_classification hn hm hp).mp h)

#print axioms compact_possible
#print axioms exists_greatest
#print axioms supremum_classification
#print axioms strict_supremum
end Belief.Odd
