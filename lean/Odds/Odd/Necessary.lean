import Odds.Odd.Force
import Odds.Odd.Variance

/-! A necessary condition on the prior for equality in the universal bound. -/
noncomputable section
namespace Belief.Odd
open Finset MeasureTheory
open scoped MeasureTheory

def count (m : ℕ) : ℝ := 2*(m:ℝ)+1
def threshold (m : ℕ) : ℝ := 1/(count m*((m:ℝ)-1))
def isolated (m k : ℕ) : ℝ := k/(count m*(((m:ℝ)-1)*k+1))
def eligible (m : ℕ) (q : ℝ) : Prop :=
  q=0 ∨ threshold m ≤ q ∨ ∃ k : ℕ, 0 < k ∧ q=isolated m k

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {b : Ω → ℝ} {r : Ω → ι → ℝ}

omit [IsProbabilityMeasure μ] in
lemma complement (h : Calibrated μ b r) :
    Calibrated μ (fun ω => 1-b ω) (fun ω i => 1-r ω i) := by
  constructor
  · filter_upwards [h.range] with ω hr
    intro i
    exact ⟨sub_nonneg.mpr (hr i).2,sub_le_self _ (hr i).1⟩
  · filter_upwards [h.bit] with ω hb
    rcases hb with he|he <;> simp [he]
  intro i g C hg hC
  let f := fun x => -g (1-x)
  have he : (fun ω => g (1-r ω i)*(1-r ω i-(1-b ω))) =
      (fun ω => f (r ω i)*(r ω i-b ω)) := by
    funext ω
    unfold f
    ring
  simp only [he]
  apply h.tested i f C (hg.comp (measurable_const.sub measurable_id)).neg
  intro x hx
  rw [show f x= -g (1-x) from rfl,norm_neg]
  exact hC _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

variable [Fintype ι] {m : ℕ} {p : ℝ}

lemma count_pos (m : ℕ) : 0 < count m := by unfold count; positivity

lemma small_step (hm : 2 ≤ m) (hp : p < threshold m) : 0 < step m (count m*p/2) := by
  have ht : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have he := (lt_div_iff₀ (mul_pos (count_pos m) (sub_pos.mpr ht))).mp hp
  unfold step
  linarith only [he]

lemma point_of_multiple (hm : 2 ≤ m) {k : ℕ}
    (he : count m*p/2=(k:ℝ)*step m (count m*p/2)) : p=isolated m k := by
  have ht : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hh : 0 < (m:ℝ)-1 := sub_pos.mpr ht
  have hn := count_pos m
  unfold step at he
  unfold isolated
  rw [eq_div_iff (by positivity)]
  linarith only [he]

theorem left_necessary (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hp : 0 ≤ p) (hu : p < 1) (hmean : (∫ ω, b ω ∂μ)=p)
    (h : Calibrated μ b r) (hs : FixedSums μ b r m (count m*p/2)) : eligible m p := by
  rcases hp.eq_or_lt with he|he
  · exact Or.inl he.symm
  rcases le_or_gt (threshold m) p with hl|hl
  · exact Or.inr (Or.inl hl)
  have hn := count_pos m
  obtain ⟨k,hk,hk'⟩ := forced_total hc hm (by positivity) (small_step hm hl)
    (hmean.trans_lt hu) h hs
  exact Or.inr (Or.inr ⟨k,hk,point_of_multiple hm hk'⟩)

theorem necessary_of_sums (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hp : UnitInterval p) (ha : Integrable b μ) (hmean : (∫ ω, b ω ∂μ)=p)
    (h : Calibrated μ b r) (hs : FixedSums μ b r m (count m*p/2)) :
    eligible m (min p (1-p)) := by
  rcases le_total p (1-p) with hl|hl
  · rw [min_eq_left hl]
    exact left_necessary hc hm hp.1 (by linarith) hmean h hs
  rw [min_eq_right hl]
  have he : (∫ ω, 1-b ω ∂μ)=1-p := by
    rw [integral_sub (integrable_const _) ha,hmean]
    simp
  apply left_necessary hc hm (sub_nonneg.mpr hp.2) (by linarith) he (complement h)
  filter_upwards [hs] with ω hw
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hc,hw]
  unfold count
  push_cast
  ring

def bit (E : Set Ω) : Ω → ℝ := E.indicator (fun _ => 1)

omit mΩ in
lemma bit_values (E : Set Ω) (ω : Ω) : bit E ω = 0 ∨ bit E ω = 1 := by
  by_cases hw : ω ∈ E <;> simp [bit,hw]

omit [IsProbabilityMeasure μ] in
lemma bit_mean {E : Set Ω} (hE : MeasurableSet E) : (∫ ω, bit E ω ∂μ) = μ.real E :=
  integral_indicator_one hE

theorem necessary (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    {E : Set Ω} (hE : MeasurableSet E) {info : ι → MeasurableSpace Ω}
    (hf : ∀ i, info i ≤ mΩ)
    (he : objective μ (bit E) info=μ.real E*(1-μ.real E)/4) :
    eligible m (min (μ.real E) (1-μ.real E)) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have ha : Integrable (bit E) μ := (integrable_const _).indicator hE
  have hb : ∀ᵐ ω ∂μ, bit E ω=0 ∨ bit E ω=1 := Filter.Eventually.of_forall (bit_values E)
  have hs := (upper_iff hf ha hb (bit_mean hE)).2.mp he
  apply necessary_of_sums hc hm ⟨measureReal_nonneg,measureReal_le_one⟩ ha (bit_mean hE)
    (calibrated hf ha hb)
  filter_upwards [hs] with ω hw
  rw [hw,hc]
  unfold count
  push_cast
  ring

theorem strict (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    {E : Set Ω} (hE : MeasurableSet E) {info : ι → MeasurableSpace Ω}
    (hf : ∀ i, info i ≤ mΩ)
    (hp : ¬eligible m (min (μ.real E) (1-μ.real E))) :
    objective μ (bit E) info<μ.real E*(1-μ.real E)/4 := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have ha : Integrable (bit E) μ := (integrable_const _).indicator hE
  have hb : ∀ᵐ ω ∂μ, bit E ω=0 ∨ bit E ω=1 := Filter.Eventually.of_forall (bit_values E)
  exact lt_of_le_of_ne (upper_iff hf ha hb (bit_mean hE)).1
    (fun he => hp (necessary hc hm hE hf he))

#print axioms necessary
#print axioms strict
end Belief.Odd
