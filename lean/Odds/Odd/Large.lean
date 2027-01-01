import Odds.Odd.Discrete

/-! The four-row model for 1/2 ≤ n p / 2 ≤ 1 and its extensions. -/
noncomputable section
namespace Belief.Odd

variable {m : ℕ} {u v l p : ℝ}

lemma repeated_pair (hv : 0 < v) (hv' : v ≤ 1) (hl : l < 1)
    (he : (m:ℝ)*(v+l)=u) :
    Clears (2*m+1) u (fun g => (m:ℝ)*(term 1 v g+ratio v l*term 1 l g)) := by
  let r := List.replicate m v++List.replicate m l
  have hr : r.length ≤ 2*m+1 := by simp [r]; omega
  have hs : r.sum=u := by simp [r,List.sum_replicate,nsmul_eq_mul]; linarith only [he]
  apply clear_by_row r hr hs (div_nonneg (sub_nonneg.mpr hv') hv.le)
  intro g
  have hn := sub_pos.mpr hl
  unfold r
  rw [bill_join,bill_repeat,bill_repeat]
  unfold term ratio
  field_simp
  ring

lemma four_rows (hm : 1 ≤ m) (ha : 1/2 ≤ u) (hu : u ≤ 1) :
    Family (2*m+1) u (fun _ => 0) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let v : ℝ := (1/2)/m
  let l : ℝ := (u-1/2)/m
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have hl : 0 ≤ l := div_nonneg (by linarith) hm0.le
  have hl' : l < 1 := (div_lt_iff₀ hm0).mpr (by linarith)
  have he : (m:ℝ)*v=1/2 := mul_div_cancel₀ _ hm0.ne'
  have hf : (m:ℝ)*l=u-1/2 := mul_div_cancel₀ _ hm0.ne'
  have h₁ := true_row_family (m := m) (u := u) ([u]++List.replicate m v)
    (by simp) (by simp [List.sum_replicate,nsmul_eq_mul,he])
  have h₂ := true_row_family (m := m) (u := u) ([1]++List.replicate m l)
    (by simp) (by simp [List.sum_replicate,nsmul_eq_mul]; linarith only [hf])
  have hw : 0 ≤ ratio v l :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hv') hl) (mul_pos hv (sub_pos.mpr hl')).le
  apply clear_all (combine h₁ h₂ hw)
  apply clear_congr (clear_add (pure_base (by omega) (by linarith only [ha]) hu)
    (repeated_pair (m := m) hv hv' hl' (by linarith only [he,hf])))
  intro g
  rw [bill_join,bill_join,bill_repeat,bill_repeat]
  simp [bill,term]
  ring

lemma count_succ (m : ℕ) : count (m+1)=count m+2 := by unfold count; push_cast; ring

lemma pad_odd (h : Success (2*m+1) p) : Success (2*(m+1)+1) p := by
  rw [show 2*(m+1)+1=2*m+1+2 by omega]
  exact pad (by omega) h

lemma large (hm : 1 ≤ m) (hp : p ≤ 1/2) (ha : 1 ≤ count m*p) : Success (2*m+1) p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt (count (m+1)*p) 2 with he|he
    · unfold Success
      rw [count_cast]
      exact four_rows hm (by linarith only [ha]) (by linarith only [he])
    rw [count_succ] at he
    have hh : 1 ≤ m := by
      by_contra! h
      rw [show m=0 by omega, count] at he
      norm_num at he
      linarith
    exact pad_odd (ih hh (by linarith only [he,hp]))

end Belief.Odd
