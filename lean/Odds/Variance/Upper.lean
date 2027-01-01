import Odds.Variance.Certificate

/-! Lift the deterministic inequality to arbitrary probability spaces by
conditional-expectation calibration, with no restriction on the three signals. -/
noncomputable section
namespace Belief.Polar
open Finset MeasureTheory
open scoped MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {b : Ω → ℝ} {info : Agent → MeasurableSpace Ω}

def posterior (μ : Measure Ω) (b : Ω → ℝ) (info : Agent → MeasurableSpace Ω) (ω : Ω) : Vec :=
  fun i => μ[b|info i] ω

def objective (μ : Measure Ω) (b : Ω → ℝ) (info : Agent → MeasurableSpace Ω) : ℝ :=
  ∫ ω, score (posterior μ b info ω) ∂μ

def bit (E : Set Ω) : Ω → ℝ := E.indicator (fun _ => 1)

omit mΩ in
lemma bit_values (E : Set Ω) (ω : Ω) : bit E ω = 0 ∨ bit E ω = 1 := by
  by_cases hw : ω ∈ E <;> simp [bit,hw]

omit [IsProbabilityMeasure μ] in
lemma bit_mean {E : Set Ω} (hE : MeasurableSet E) : (∫ ω, bit E ω ∂μ) = μ.real E :=
  integral_indicator_one hE

omit [IsProbabilityMeasure μ] in
lemma posterior_meas (hf : ∀ i, info i ≤ mΩ) :
    Measurable (posterior μ b info) :=
  Measurable.of_eval fun i => (stronglyMeasurable_condExp.mono (hf i)).measurable

lemma score_cont : Continuous score := by
  unfold score avg
  fun_prop

lemma score_bound {r : Vec} (hr : ∀ i, InUnit (r i)) : ‖score r‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ score r by unfold score; positivity)]
  have he (i : Agent) : (r i)^2 ≤ 1 := pow_le_one₀ (hr i).1 (hr i).2
  rw [score_eq,quad]
  linarith only [he 0,he 1,he 2,mul_nonneg (hr 0).1 (hr 1).1,
    mul_nonneg (hr 1).1 (hr 2).1,mul_nonneg (hr 2).1 (hr 0).1]

theorem transfer {V : ℝ} (hf : ∀ i, info i ≤ mΩ) (ha : Integrable b μ)
    (hb : ∀ᵐ ω ∂μ, b ω=0 ∨ b ω=1) (hc : Certified (∫ ω, b ω ∂μ) V) :
    objective μ b info ≤ V := by
  obtain ⟨g,C,a,d,hg,hC,he,hcert⟩ := hc
  let r := posterior μ b info
  let F := fun ω => score (r ω)
  let G := fun ω => a+(d-a)*b ω+wages g (b ω) (r ω)
  have hr : ∀ᵐ ω ∂μ, ∀ i, InUnit (r ω i) :=
    Filter.eventually_all.mpr fun i => posterior_range (hf i) ha hb
  have hleft : Integrable F μ := by
    refine Integrable.of_bound (score_cont.measurable.comp (posterior_meas hf)).aestronglyMeasurable 1 ?_
    filter_upwards [hr] with ω hw
    exact score_bound hw
  let u := fun i ω => g (r ω i)*(r ω i-b ω)
  have hu : ∀ i, Integrable (u i) μ ∧ (∫ ω, u i ω ∂μ) = 0 :=
    fun i => payoff_bounded (hf i) ha hb hg hC
  have hs := integrable_finsetSum univ (f := u) (fun i _ => (hu i).1)
  have hk : Integrable (fun ω => a+(d-a)*b ω) μ := (integrable_const a).add (ha.const_mul (d-a))
  have hright : Integrable G μ := hk.add hs
  have hg' : (∫ ω, G ω ∂μ) = V := by
    change (∫ ω, a+(d-a)*b ω+∑ i, u i ω ∂μ)=V
    rw [integral_add hk hs,integral_add (integrable_const a) (ha.const_mul (d-a)),
      integral_const_mul,integral_finsetSum _ (fun i _ => (hu i).1),
      sum_eq_zero (fun i _ => (hu i).2),add_zero]
    simpa using he
  have hle : F ≤ᵐ[μ] G := by
    filter_upwards [hr,hb] with ω hw ht
    exact hcert _ _ ht hw
  exact (integral_mono_ae hleft hright hle).trans_eq hg'

theorem upper {E : Set Ω} (hE : MeasurableSet E) (hf : ∀ i, info i ≤ mΩ) :
    objective μ (bit E) info ≤ value (μ.real E) := by
  apply transfer (b := bit E) hf ((integrable_const _).indicator hE)
    (Filter.Eventually.of_forall (bit_values E))
  rw [bit_mean hE]
  exact certified ⟨measureReal_nonneg,measureReal_le_one⟩

def possible (p : ℝ) : Set ℝ :=
  {z | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (E : Set Ω)
      (info : Agent → MeasurableSpace Ω), IsProbabilityMeasure μ ∧ MeasurableSet E ∧
      μ.real E = p ∧ (∀ i, info i ≤ mΩ) ∧ objective μ (bit E) info=z}

end Belief.Polar
