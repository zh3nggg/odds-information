import Odds.Odd.Grid

/-! Arithmetic of deterministic rows under equality in the variance bound. -/
noncomputable section
namespace Belief.Odd
open Finset

variable {ι : Type*} [Fintype ι] {m : ℕ} {u x : ℝ} {r : ι → ℝ}

def ones (r : ι → ℝ) : ℕ := (univ.filter (fun i => r i=1)).card

lemma ones_eq (r : ι → ℝ) : (ones r : ℝ) = ∑ i, if r i=1 then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [ones]

lemma ones_le (hr : ∀ i, 0 ≤ r i) : (ones r : ℝ) ≤ ∑ i, r i := by
  rw [ones_eq]
  apply sum_le_sum
  intro i _
  split
  · linarith
  exact hr i

lemma sum_deficit (u : ℝ) (r : ι → ℝ) :
    (∑ i, deficit u (r i)) + (∑ i, r i) =
      Fintype.card ι * u + (1-u)*(ones r : ℝ) := by
  rw [ones_eq,← sum_add_distrib,mul_sum,← nsmul_eq_mul,← card_univ,← sum_const,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold deficit
  split_ifs with h
  · rw [h]; ring
  ring

lemma deficit_nn (h : x=1 ∨ x ≤ u) : 0 ≤ deficit u x := by
  unfold deficit
  split <;> grind

lemma bound_half (hm : 2 ≤ m) (hu : 0 ≤ u) (hd : 0 < step m u) : u < 1/2 := by
  have hn : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold step at hd
  linarith only [hd,mul_le_mul_of_nonneg_right hn hu]

lemma true_count (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hu : 0 ≤ u) (hd : 0 < step m u)
    (hn : ∀ i, 0 ≤ r i) (hr : ∀ i, r i=1 ∨ r i ≤ u)
    (hs : ∑ i, r i = u+(m:ℝ)+1/2) : ones r=m := by
  have hh := bound_half hm hu hd
  have he := sum_deficit u r
  rw [hc,hs] at he
  push_cast at he
  have hnn := sum_nonneg (s := univ) (fun i _ => deficit_nn (hr i))
  have hl := ones_le hn
  refine le_antisymm ?_ ?_
  · by_contra! h
    have hg : (m:ℝ)+1 ≤ (ones r:ℝ) := by exact_mod_cast (show m+1 ≤ ones r by omega)
    linarith only [hg,hl,hs,hh]
  by_contra! h
  have hg : (ones r:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show ones r+1 ≤ m by omega)
  have ht := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-u by linarith)
  unfold step at hd
  linarith only [he,hnn,ht,hh,hd]

lemma true_row (hc : Fintype.card ι=2*m+1) (hm : 2 ≤ m)
    (hu : 0 ≤ u) (hd : 0 < step m u)
    (hn : ∀ i, 0 ≤ r i) (hr : ∀ i, r i=1 ∨ r i ≤ u)
    (hs : ∑ i, r i = u+(m:ℝ)+1/2) {K : ℕ}
    (hcut : ∀ i, cutoff (step m u) K (deficit u (r i))) (j : ι) :
    r j=1 ∨ cutoff (step m u) (K+1) (r j) := by
  classical
  by_cases hj : r j=1
  · exact Or.inl hj
  have he := sum_deficit u r
  rw [hc,hs,true_count hc hm hu hd hn hr hs] at he
  push_cast at he
  have hl := sum_erase_add _ (fun i => deficit u (r i)) (mem_univ j)
  rw [show deficit u (r j)=u-r j by simp [deficit,hj]] at hl
  have eq : r j = step m u + ∑ i ∈ univ.erase j, deficit u (r i) := by
    unfold step
    linarith only [he,hl]
  right
  rw [eq]
  exact cutoff_next (cutoff_sum _ _ (fun i _ => hcut i) (fun i _ => deficit_nn (hr i)))

lemma false_row (hn : ∀ i, 0 ≤ r i) (hs : ∑ i, r i=u)
    {d : ℝ} {K : ℕ} (hcut : ∀ i, cutoff d K (r i)) (j : ι) : cutoff d K (u-r j) := by
  classical
  rw [← hs,← sum_erase_eq_sub (mem_univ j)]
  exact cutoff_sum _ _ (fun i _ => hcut i) (fun i _ => hn i)

end Belief.Odd
