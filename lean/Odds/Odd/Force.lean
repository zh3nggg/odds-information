import Odds.Odd.Rows
import Odds.Odd.Pass

/-!
Quantization is an almost sure consequence of calibration and the two
constant row sums. No preliminary discreteness hypothesis or regular
conditional distribution is needed.
-/
noncomputable section
namespace Belief.Odd
open Finset MeasureTheory
open scoped MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {b : Ω → ℝ} {r : Ω → ι → ℝ}
  [Fintype ι] {m : ℕ} {u : ℝ}

def FixedSums (μ : Measure Ω) (b : Ω → ℝ) (r : Ω → ι → ℝ) (m : ℕ) (u : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∑ i, r ω i = u+((m:ℝ)+1/2)*b ω

lemma false_bound (h : Calibrated μ b r) (hs : FixedSums μ b r m u) :
    ∀ᵐ ω ∂μ, ∀ i, r ω i=1 ∨ r ω i ≤ u := by
  apply Filter.eventually_all.mpr
  intro i
  apply spread h i (Or.inr rfl) (S := Set.Iic u) measurableSet_Iic
  filter_upwards [h.bit,h.range,hs] with ω hb hr he
  intro hne
  rw [hb.resolve_right hne,mul_zero,add_zero] at he
  exact (single_le_sum (f := r ω) (fun j _ => (hr j).1) (mem_univ i)).trans_eq he

lemma forced_cutoff (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hu : 0 ≤ u) (hd : 0 < step m u)
    (h : Calibrated μ b r) (hs : FixedSums μ b r m u) (K : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i, r ω i=1 ∨ cutoff (step m u) K (r ω i) := by
  induction K with
  | zero =>
    filter_upwards [h.range] with ω hr
    intro i
    exact Or.inr (Or.inr (by simpa using (hr i).1))
  | succ K ih =>
    have hh := bound_half hm hu hd
    have hl := false_bound h hs
    have aux : ∀ᵐ ω ∂μ, ∀ i, cutoff (step m u) K (deficit u (r ω i)) := by
      apply Filter.eventually_all.mpr
      intro i
      have hh' : ∀ᵐ ω ∂μ, b ω≠1 → cutoff (step m u) K (u-r ω i) := by
        filter_upwards [h.bit,h.range,hs,ih] with ω hb hr he hi
        intro hne
        rw [hb.resolve_right hne,mul_zero,add_zero] at he
        apply false_row (fun j => (hr j).1) he _ i
        intro j
        have hv := (single_le_sum (f := r ω) (fun k _ => (hr k).1) (mem_univ j)).trans_eq he
        exact (hi j).resolve_left (by linarith)
      have ht := spread h i (Or.inr rfl) (measurable_difference (step m u) u K) hh'
      filter_upwards [ht] with ω hw
      unfold deficit
      split
      · exact Or.inl (zero_multiple _)
      · exact hw.resolve_left (by assumption)
    apply Filter.eventually_all.mpr
    intro i
    have hh' : ∀ᵐ ω ∂μ, b ω≠0 → r ω i=1 ∨ cutoff (step m u) (K+1) (r ω i) := by
      filter_upwards [h.bit,h.range,hs,hl,aux] with ω hb hr he hv ha
      intro hne
      rw [hb.resolve_left hne,mul_one] at he
      apply true_row hc hm hu hd (fun j => (hr j).1) hv _ ha i
      linarith only [he]
    have ht := spread h i (Or.inl rfl) (measurable_or_one (step m u) (K+1)) hh'
    filter_upwards [ht] with ω hw
    rcases hw with he|he
    · exact Or.inr (Or.inl (by rw [he]; exact zero_multiple _))
    exact he

theorem quantized (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hu : 0 ≤ u) (hd : 0 < step m u)
    (h : Calibrated μ b r) (hs : FixedSums μ b r m u) :
    ∀ᵐ ω ∂μ, ∀ i, r ω i=1 ∨ multiple (step m u) (r ω i) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/step m u)
  have he := (div_lt_iff₀ hd).mp hK
  filter_upwards [forced_cutoff hc hm hu hd h hs K,h.range] with ω hw hr
  intro i
  rcases hw i with ha|ha|ha
  · exact Or.inl ha
  · exact Or.inr ha
  exact False.elim (by linarith only [he,ha,(hr i).2])

theorem forced_total (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hu : 0 < u) (hd : 0 < step m u) (hp : (∫ ω, b ω ∂μ)<1)
    (h : Calibrated μ b r) (hs : FixedSums μ b r m u) :
    ∃ k : ℕ, 0 < k ∧ u=(k:ℝ)*step m u := by
  have ha := quantized hc hm hu.le hd h hs
  have hh := bound_half hm hu.le hd
  have hf : ∃ ω, b ω=0 ∧ (∀ i, UnitInterval (r ω i)) ∧ (∑ i, r ω i=u) ∧
      (∀ i, r ω i=1 ∨ multiple (step m u) (r ω i)) := by
    by_contra ht
    have he : b =ᵐ[μ] (fun _ => 1) := by
      filter_upwards [h.bit,h.range,hs,ha] with ω hb hr he hv
      rcases hb with h0|h1
      · rw [h0,mul_zero,add_zero] at he
        exact False.elim (ht ⟨ω,h0,hr,he,hv⟩)
      exact h1
    have he' : (∫ ω, b ω ∂μ)=1 := by rw [integral_congr_ae he]; simp
    linarith only [he',hp]
  obtain ⟨ω,_,hr,he,hv⟩ := hf
  have ht : ∀ i, multiple (step m u) (r ω i) := by
    intro i
    have hle := (single_le_sum (f := r ω) (fun k _ => (hr k).1) (mem_univ i)).trans_eq he
    exact (hv i).resolve_left (by linarith)
  have hs' : multiple (step m u) u := by
    apply (show multiple (step m u) (∑ i, r ω i) → multiple (step m u) u from
      fun hz => he ▸ hz)
    classical
    generalize (univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact zero_multiple _
    | @insert a s hi ih => rw [sum_insert hi]; exact multiple_add (ht a) ih
  obtain ⟨k,hk⟩ := hs'
  refine ⟨k,Nat.pos_of_ne_zero ?_,hk⟩
  intro hk0
  simp [hk0] at hk
  exact hu.ne' hk

end Belief.Odd
