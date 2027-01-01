import Odds.Tail.Split
import Odds.Tail.FalseSide
import Mathlib.Data.Finset.Powerset

/-! Separate the m largest and the m+1 smallest reports. If a smaller
report exceeds 2mt, its rank forces the large reports to pay more. -/
noncomputable section
namespace Belief.Tail
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
  {m t : ℝ} {k : ℕ}

lemma ranks (hc : Fintype.card ι=2*k+1) (r : ι → ℝ) :
    ∃ U : Finset ι, U.card=k ∧ (Uᶜ).card=k+1 ∧ ∀ i ∈ U, ∀ j ∈ Uᶜ, r j ≤ r i := by
  have hn : (powersetCard k (univ : Finset ι)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,hc]; omega)
  obtain ⟨U,hU,hmax⟩ := exists_max_image _ (fun S : Finset ι => ∑ i ∈ S, r i) hn
  have hs := (mem_powersetCard.mp hU).2
  refine ⟨U,hs,by rw [card_compl,hc,hs]; omega,?_⟩
  intro i hi j hj
  have hj' := mem_compl.mp hj
  have he : j ∉ U.erase i := fun h => hj' (mem_of_mem_erase h)
  have ht := hmax (insert j (U.erase i)) (mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_insert_of_notMem he,card_erase_add_one hi,hs]⟩)
  rw [sum_insert he] at ht
  linarith only [ht,sum_erase_add _ r hi]

def base (m t x : ℝ) := 2*W m t x + 2*a m t*x-x^2

lemma upper_base (m t x : ℝ) : upperPart m t x=base m t x+(1-2*a m t) := by
  unfold base upperPart W
  ring

lemma lower_base (m t x : ℝ) : lowerPart m t x=base m t x+(2*m*t^3-(4*m+1)*t^2) := by
  unfold base lowerPart a
  ring

lemma ranks_identity (U : Finset ι) (hU : (U.card:ℝ)=m) (hV : ((Uᶜ).card:ℝ)=m+1)
    (r : ι → ℝ) (t : ℝ) :
    onContact m t+cross r+2*(∑ i, W m t (r i))-2*m*total r =
      ((∑ i ∈ Uᶜ, r i)-(∑ i ∈ U, (1-r i))-a m t)^2+
      (∑ i ∈ U, upperPart m t (r i))+(∑ i ∈ Uᶜ, lowerPart m t (r i)) := by
  have hu : (∑ i ∈ U, upperPart m t (r i)) =
      (∑ i ∈ U, base m t (r i))+m*(1-2*a m t) := by
    simp_rw [upper_base]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hU]
  have hv : (∑ i ∈ Uᶜ, lowerPart m t (r i)) =
      (∑ i ∈ Uᶜ, base m t (r i))+(m+1)*(2*m*t^3-(4*m+1)*t^2) := by
    simp_rw [lower_base]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hV]
  have he : (∑ i ∈ U, base m t (r i))+(∑ i ∈ Uᶜ, base m t (r i)) =
      2*(∑ i, W m t (r i))+2*a m t*total r-∑ i, (r i)^2 := by
    rw [sum_add_sum_compl]
    unfold base total
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  have hs : (∑ i ∈ Uᶜ, r i)-(∑ i ∈ U, (1-r i)) = total r-m := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hU]
    unfold total
    linarith only [sum_add_sum_compl U r]
  rw [hu,hv,hs]
  unfold a at he ⊢
  unfold onContact cross
  linarith only [he]

lemma ranks_slack (h : Good m t) (hr : ∀ i, UnitInterval (r i))
    (U : Finset ι) (hne : (Uᶜ).Nonempty) (ho : ∀ i ∈ U, ∀ j ∈ Uᶜ, r j ≤ r i) :
    0 ≤ ((∑ i ∈ Uᶜ, r i)-(∑ i ∈ U, (1-r i))-a m t)^2+
      (∑ i ∈ U, upperPart m t (r i))+(∑ i ∈ Uᶜ, lowerPart m t (r i)) := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ r hne
  rcases le_or_gt (r j) (2*m*t) with hv|hv
  · exact add_nonneg (add_nonneg (sq_nonneg _)
      (sum_nonneg fun i _ => upper_nn h (hr i)))
      (sum_nonneg fun i hi => lower_nn h ((hmax i hi).trans hv))
  have hu : 2*(r j-a m t)*(∑ i ∈ U, (1-r i)) ≤ ∑ i ∈ U, upperPart m t (r i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => upper_high h (hr i) (ho i hi j hj)
  have hl : -(r j-a m t)*(∑ i ∈ (Uᶜ).erase j, r i) ≤
      ∑ i ∈ (Uᶜ).erase j, lowerPart m t (r i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => lower_other h (hr i) hv (hmax i (mem_of_mem_erase hi))
  have hn : 0 ≤ ∑ i ∈ (Uᶜ).erase j, r i := sum_nonneg fun i _ => (hr i).1
  have hz : 0 ≤ r j-a m t := by linarith only [hv,a_le h]
  rw [← sum_erase_add _ r hj,← sum_erase_add _ (fun i => lowerPart m t (r i)) hj]
  linarith only [hu,hl,lower_max h hv,mul_nonneg hz hn,
    sq_nonneg ((∑ i ∈ (Uᶜ).erase j, r i)-(∑ i ∈ U, (1-r i)))]

omit [DecidableEq ι] in
theorem true_side (hc : Fintype.card ι=2*k+1) (h : Good (k:ℝ) t)
    (hr : ∀ i, UnitInterval (r i)) :
    2*(k:ℝ)*total r ≤ onContact k t+cross r+2*(∑ i, W k t (r i)) := by
  classical
  obtain ⟨U,hU,hV,ho⟩ := ranks hc r
  have hne : (Uᶜ).Nonempty := card_pos.mp (by omega)
  have he := ranks_identity (m := k) U (by exact_mod_cast hU) (by exact_mod_cast hV) r t
  apply sub_nonneg.mp
  rw [he]
  exact ranks_slack h hr U hne ho

end Belief.Tail
