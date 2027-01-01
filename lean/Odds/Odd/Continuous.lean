import Odds.Odd.Large
import Odds.Odd.Quarter

/-! Reduction to the smallest applicable odd population. At that size at
most two filler slots are needed. All real priors use finite models. -/
noncomputable section
namespace Belief.Odd

variable {m : ℕ} {u p : ℝ}

lemma middle_rows (hm : 3 ≤ m) (hu : 0 < u) (hu' : u < 1/2)
    (hl : ((m:ℝ)-3)*u < 1/2) (hr : 1/2 ≤ ((m:ℝ)-1)*u) :
    Family (2*m+1) u (fun _ => 0) := by
  rcases hr.lt_or_eq with he|he
  · rcases le_or_gt (((m:ℝ)-2)*u) (1/2) with hc|hc
    · apply choose_rows (k := 1) (h := m-2) hm (Or.inl rfl) (by omega) (by omega) hu hu'
      · rw [Nat.cast_sub (by omega : 2 ≤ m)]
        push_cast
        exact hc
      rw [Nat.cast_sub (by omega : 2 ≤ m)]
      push_cast
      linarith only [he]
    have hm' : 4 ≤ m := by
      by_contra! h
      rw [show m=3 by omega] at hc
      norm_num at hc
      linarith
    apply choose_rows (k := 2) (h := m-3) hm (Or.inr ⟨rfl,hm'⟩) (by omega) (by omega) hu hu'
    · rw [Nat.cast_sub hm]
      push_cast
      exact hl.le
    rw [Nat.cast_sub hm]
    push_cast
    linarith only [hc]
  exact end_rows (by omega) hu hu'.le he.symm

lemma threshold_pos (hm : 2 ≤ m) : 0 < threshold m := by
  have ht : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  exact div_pos one_pos (mul_pos (count_pos m) (sub_pos.mpr ht))

lemma threshold_le (hm : 2 ≤ m) : threshold m ≤ p ↔ 1/2 ≤ ((m:ℝ)-1)*(count m*p/2) := by
  have ht : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  unfold threshold
  rw [div_le_iff₀ (mul_pos (count_pos m) (sub_pos.mpr ht))]
  constructor <;> intro he <;> linarith only [he]

lemma continuous_step (hm : 2 ≤ m) (hp : p ≤ 1/2) (hb : threshold m ≤ p)
    (ih : 2 ≤ m-1 → threshold (m-1) ≤ p → Success (2*(m-1)+1) p) :
    Success (2*m+1) p := by
  have hp0 := (threshold_pos hm).trans_le hb
  have hn := count_pos m
  have hu : 0 < count m*p/2 := by positivity
  have hr := (threshold_le hm).mp hb
  rcases le_or_gt 1 (count m*p) with ha|ha
  · exact large (by omega) hp ha
  have hm' : 3 ≤ m := by
    by_contra! h
    rw [show m=2 by omega] at hr ha
    norm_num at hr
    linarith
  rcases le_or_gt (threshold (m-1)) p with hl|hl
  · have hh := pad_odd (ih (by omega) hl)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
    exact hh
  have ht := lt_of_not_ge (mt (threshold_le (m := m-1) (p := p) (by omega)).mpr hl.not_ge)
  have he : ((m:ℝ)-3)*(count m*p/2) < 1/2 := by
    unfold count at ht ⊢
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at ht
    linarith only [hp0,ht]
  unfold Success
  rw [count_cast]
  exact middle_rows hm' hu (by linarith only [ha]) he hr

lemma continuous_success (hm : 2 ≤ m) (hp : p ≤ 1/2) (hb : threshold m ≤ p) :
    Success (2*m+1) p := by
  induction m with
  | zero => omega
  | succ m ih =>
    apply continuous_step hm hp hb
    simpa using ih

lemma zero_success (n : ℕ) : Success n 0 := by
  unfold Success
  apply cost_congr (false_row_family [] (n := n) (by simp) (u := n*0/2) (by simp))
  intro g
  simp [bill]

lemma left_success (hm : 2 ≤ m) (hp : p ≤ 1/2) (he : eligible m p) : Success (2*m+1) p := by
  rcases he with h|h|⟨k,hk,h⟩
  · rw [h]; exact zero_success _
  · exact continuous_success hm hp h
  rw [h]
  exact isolated_success hm hk

theorem sufficient (hm : 2 ≤ m) (he : eligible m (min p (1-p))) :
    Success (2*m+1) p := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h] at he
    exact left_success hm (by linarith) he
  rw [min_eq_right h] at he
  exact mirror_success (left_success hm (by linarith) he)

end Belief.Odd
