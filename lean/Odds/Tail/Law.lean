import Odds.Tail.Ranks
import Odds.Odd.Variance

/-! Lift the scalar inequalities to arbitrary probability spaces. -/
noncomputable section
namespace Belief.Tail
open Finset MeasureTheory
open scoped MeasureTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {k : ℕ} {t p b : ℝ}

def payroll (m t b : ℝ) (r : ι → ℝ) : ℝ := ∑ i, price m t (r i)*(r i-b)

lemma variance_eq (r : ι → ℝ) :
    (Fintype.card ι:ℝ)^2*Odd.variance r=(Fintype.card ι:ℝ)*(∑ i, (r i)^2)-(total r)^2 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hv : (∑ i, (r i-Odd.mean r)^2) = (∑ i, (r i)^2) -
      2*Odd.mean r*(∑ i, r i)+(Fintype.card ι:ℝ)*(Odd.mean r)^2 := by
    rw [mul_sum,← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [Odd.variance,total,hv,Odd.mean_total r]
  field_simp
  ring

omit [Nonempty ι] in
lemma payroll_off (m t : ℝ) (r : ι → ℝ) :
    payroll m t 0 r=m*(∑ i, (r i)^2)-∑ i, P m t (r i) := by
  rw [payroll,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold price P
  ring

omit [Nonempty ι] in
lemma payroll_on (m t : ℝ) (r : ι → ℝ) :
    payroll m t 1 r=m*(∑ i, (r i)^2)-m*total r+∑ i, W m t (r i) := by
  rw [payroll,total,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold price W
  ring

lemma certificate (hc : Fintype.card ι=2*k+1) (h : Good (k:ℝ) t)
    (hb : b=0 ∨ b=1) (hr : ∀ i, UnitInterval (r i)) :
    (Fintype.card ι:ℝ)^2*Odd.variance r ≤
      offContact k t+(onContact k t-offContact k t)*b+2*payroll k t b r := by
  rw [variance_eq,hc]
  push_cast
  rcases hb with rfl|rfl
  · rw [payroll_off]
    have he := false_side h (fun i => (hr i).1)
    unfold cross at he
    linarith only [he]
  rw [payroll_on]
  have he := true_side hc h hr
  unfold cross at he
  linarith only [he]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : Ω → ℝ} {info : ι → MeasurableSpace Ω}

theorem transfer (hc : Fintype.card ι=2*k+1) (h : Good (k:ℝ) t)
    (hf : ∀ i, info i ≤ mΩ) (ha : Integrable B μ)
    (hb : ∀ᵐ ω ∂μ, B ω=0 ∨ B ω=1) (hp : (∫ ω, B ω ∂μ)=p) :
    (Fintype.card ι:ℝ)^2*Odd.objective μ B info ≤
      offContact k t+(onContact k t-offContact k t)*p := by
  let r := Odd.reports μ B info
  let a := offContact k t
  let d := onContact k t
  let F := fun ω => (Fintype.card ι:ℝ)^2*Odd.variance (r ω)
  let G := fun ω => a+(d-a)*B ω+2*payroll k t (B ω) (r ω)
  have hr := (Odd.calibrated hf ha hb).range
  have hleft : Integrable F μ := by
    apply Integrable.const_mul
    refine Integrable.of_bound (Odd.variance_cont.measurable.comp
      (Odd.reports_meas hf)).aestronglyMeasurable 1 ?_
    filter_upwards [hr] with ω hw
    exact Odd.variance_bound hw
  let u := fun i ω => price k t (r ω i)*(r ω i-B ω)
  have hu : ∀ i, Integrable (u i) μ ∧ (∫ ω, u i ω ∂μ) = 0 :=
    fun i => payoff_bounded (hf i) ha hb (price_meas _ _) (fun _ hx => price_bound h hx)
  have hs := integrable_finsetSum univ (f := u) (fun i _ => (hu i).1)
  have hk : Integrable (fun ω => a+(d-a)*B ω) μ :=
    (integrable_const _).add (ha.const_mul _)
  have hright : Integrable G μ := hk.add (hs.const_mul 2)
  have hg : (∫ ω, G ω ∂μ) = a+(d-a)*p := by
    change (∫ ω, a+(d-a)*B ω+2*∑ i, u i ω ∂μ)=_
    rw [integral_add hk (hs.const_mul 2),integral_add (integrable_const _) (ha.const_mul _),
      integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => (hu i).1),hp,
      sum_eq_zero (fun i _ => (hu i).2)]
    simp
  have hle : F ≤ᵐ[μ] G := by
    filter_upwards [hb,hr] with ω ht hw
    exact certificate hc h ht hw
  rw [Odd.objective,← integral_const_mul]
  exact (integral_mono_ae hleft hright hle).trans_eq hg

end Belief.Tail
