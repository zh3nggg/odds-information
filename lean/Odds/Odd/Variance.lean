import Odds.Odd.Pass

/-! Equality in the universal population variance inequality. -/
noncomputable section
namespace Belief.Odd
open Finset MeasureTheory
open scoped MeasureTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def mean (r : ι → ℝ) : ℝ := (∑ i, r i)/Fintype.card ι
def variance (r : ι → ℝ) : ℝ := (∑ i, (r i-mean r)^2)/Fintype.card ι
def price {ι : Type*} [Fintype ι] (p x : ℝ) := (x-p)/Fintype.card ι

def rhs (p b : ℝ) (r : ι → ℝ) :=
  p^2/4+(1-2*p)/4*b+∑ i, price (ι := ι) p (r i)*(r i-b)

lemma mean_total (r : ι → ℝ) : ∑ i, r i = (Fintype.card ι:ℝ)*mean r := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold mean
  field_simp

lemma variance_identity (p b : ℝ) (r : ι → ℝ) (hb : b=0 ∨ b=1) :
    variance r + (mean r-(p+b)/2)^2 = rhs p b r := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hv : (∑ i, (r i-mean r)^2) = (∑ i, (r i)^2) -
      2*mean r*(∑ i, r i)+(Fintype.card ι:ℝ)*(mean r)^2 := by
    rw [mul_sum,← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hg : (∑ i, price (ι := ι) p (r i)*(r i-b)) =
      ((∑ i, (r i)^2) - (p+b)*(∑ i, r i)+(Fintype.card ι:ℝ)*(p*b))/Fintype.card ι := by
    rw [mul_sum,← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib,← sum_add_distrib,
      sum_div]
    apply sum_congr rfl
    intro i _
    unfold price
    rw [card_univ]
    ring
  rw [variance,rhs,hv,hg,mean_total r]
  rcases hb with rfl|rfl <;> field_simp <;> ring

lemma bound_iff (p b : ℝ) (r : ι → ℝ) (hb : b=0 ∨ b=1) :
    variance r ≤ rhs p b r ∧
    (variance r = rhs p b r ↔ ∑ i, r i=(Fintype.card ι:ℝ)*((p+b)/2)) := by
  rw [← variance_identity p b r hb,mean_total]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),?_⟩
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [mul_right_inj' hn.ne']
  constructor
  · intro he
    nlinarith only [he]
  intro he
  rw [he]
  ring

omit [Nonempty ι] in
lemma variance_cont : Continuous (variance (ι := ι)) := by
  unfold variance mean
  fun_prop

lemma variance_bound {r : ι → ℝ} (hr : ∀ i, UnitInterval (r i)) : ‖variance r‖ ≤ 1 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm : UnitInterval (mean r) := by
    unfold mean
    refine ⟨div_nonneg (sum_nonneg fun i _ => (hr i).1) hn.le, (div_le_iff₀ hn).mpr ?_⟩
    simpa using sum_le_sum (s := univ) (fun i _ => (hr i).2)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ variance r by unfold variance; positivity)]
  unfold variance
  apply (div_le_iff₀ hn).mpr
  have hh (i : ι) : (r i-mean r)^2 ≤ 1 := by
    rw [← sq_abs]
    apply pow_le_one₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [hm.2,(hr i).1],by linarith only [hm.1,(hr i).2]⟩
  simpa using sum_le_sum (s := univ) (fun i _ => hh i)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {b : Ω → ℝ} {info : ι → MeasurableSpace Ω}

def reports (μ : Measure Ω) (b : Ω → ℝ) (info : ι → MeasurableSpace Ω) (ω : Ω) : ι → ℝ :=
  fun i => μ[b|info i] ω

def objective (μ : Measure Ω) (b : Ω → ℝ) (info : ι → MeasurableSpace Ω) : ℝ :=
  ∫ ω, variance (reports μ b info ω) ∂μ

omit [Nonempty ι] in
lemma calibrated (hf : ∀ i, info i ≤ mΩ) (ha : Integrable b μ)
    (hb : ∀ᵐ ω ∂μ, b ω=0 ∨ b ω=1) : Calibrated μ b (reports μ b info) :=
  ⟨Filter.eventually_all.mpr fun i => posterior_range (hf i) ha hb,hb,
   fun i _ _ hg hC => payoff_bounded (hf i) ha hb hg hC⟩

omit [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] in
lemma reports_meas (hf : ∀ i, info i ≤ mΩ) :
    Measurable (reports μ b info) :=
  Measurable.of_eval fun i => (stronglyMeasurable_condExp.mono (hf i)).measurable

theorem upper_iff (hf : ∀ i, info i ≤ mΩ) (ha : Integrable b μ)
    (hb : ∀ᵐ ω ∂μ, b ω=0 ∨ b ω=1) {p : ℝ} (hp : (∫ ω, b ω ∂μ)=p) :
    objective μ b info ≤ p*(1-p)/4 ∧
    (objective μ b info = p*(1-p)/4 ↔
      ∀ᵐ ω ∂μ, ∑ i, reports μ b info ω i = (Fintype.card ι:ℝ)*((p+b ω)/2)) := by
  let r := reports μ b info
  let F := fun ω => variance (r ω)
  let G := fun ω => rhs p (b ω) (r ω)
  have hr := (calibrated hf ha hb).range
  have hleft : Integrable F μ := by
    refine Integrable.of_bound (variance_cont.measurable.comp (reports_meas hf)).aestronglyMeasurable 1 ?_
    filter_upwards [hr] with ω hw
    exact variance_bound hw
  let u := fun i ω => price (ι := ι) p (r ω i)*(r ω i-b ω)
  have hg : Continuous (price (ι := ι) p) := by unfold price; fun_prop
  have hu : ∀ i, Integrable (u i) μ ∧ (∫ ω, u i ω ∂μ) = 0 :=
    fun i => calibrated_payoff (hf i) ha hb hg
  have hs := integrable_finsetSum univ (f := u) (fun i _ => (hu i).1)
  have hk : Integrable (fun ω => p^2/4+(1-2*p)/4*b ω) μ :=
    (integrable_const _).add (ha.const_mul _)
  have hright : Integrable G μ := hk.add hs
  have hg' : (∫ ω, G ω ∂μ) = p*(1-p)/4 := by
    change (∫ ω, p^2/4+(1-2*p)/4*b ω+∑ i, u i ω ∂μ)=_
    rw [integral_add hk hs,integral_add (integrable_const _) (ha.const_mul _),
      integral_const_mul,integral_finsetSum _ (fun i _ => (hu i).1),hp,
      sum_eq_zero (fun i _ => (hu i).2)]
    simp
    ring
  have hle : F ≤ᵐ[μ] G := by
    filter_upwards [hb] with ω ht
    exact (bound_iff p _ _ ht).1
  refine ⟨(integral_mono_ae hleft hright hle).trans_eq hg',?_⟩
  have he : objective μ b info = p*(1-p)/4 ↔ F =ᵐ[μ] G := by
    rw [← hg']
    exact integral_eq_iff_of_ae_le hleft hright hle
  rw [he]
  constructor
  · intro h
    filter_upwards [hb,h] with ω ht hw
    exact (bound_iff p _ (r ω) ht).2.mp hw
  intro h
  filter_upwards [hb,h] with ω ht hw
  exact (bound_iff p _ (r ω) ht).2.mpr hw

end Belief.Odd
