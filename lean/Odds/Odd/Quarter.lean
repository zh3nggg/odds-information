import Odds.Odd.Filler

/-!
Two true rows suffice in each quarter of the reduced parameter interval.
The large weight w is chosen to balance the complementary pair x and u-x.
-/
noncomputable section
namespace Belief.Odd

variable {m h k : ℕ} {u x d : ℝ}

lemma choose_quarter (hx : 0 ≤ x) (hx' : x < u) :
    ∃ d, Quarter u d ∧ x < d ∧ d ≤ x+u/4 := by
  rcases lt_or_ge x (u/4) with h|h
  · exact ⟨_,Or.inl rfl,h,by linarith⟩
  rcases lt_or_ge x (u/2) with h'|h'
  · exact ⟨_,Or.inr (Or.inl rfl),h',by linarith⟩
  rcases lt_or_ge x (3*u/4) with h''|h''
  · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),h'',by linarith⟩
  exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),hx',by linarith⟩

lemma quarter_rows (hm : 3 ≤ m) (hk : k=1 ∨ (k=2 ∧ 4 ≤ m))
    (hh : 1 ≤ h) (he : h+k+1=m) (hu : 0 < u) (hu' : u < 1/2)
    (hx : 3*u/4 ≤ x) (hx' : x < u) (hd : Quarter u d)
    (ha : h*u+x+d=u+1/2) : Family (2*m+1) u (fun _ => 0) := by
  let y := u-x
  have hy : 0 < y := by unfold y; linarith
  have hy' : y ≤ 1 := by unfold y; linarith
  have hxy : 3*y ≤ x := by unfold y; linarith
  have hx1 : x < 1 := by linarith
  have hv : u ≤ 1 := by linarith
  let w := ratio y x-2
  have hw : 1 ≤ w := by unfold w; linarith only [ratio_at_least hy hx1 hxy]
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨l,r,hl,hr,hl',hr',hf⟩ := fillers (n := 2*m+1) (k := k)
    (by omega) (by omega) hu hv hw hd
  let c := List.replicate (h-1) u
  have hc : c.sum=((h:ℝ)-1)*u := by
    simp [c,List.sum_replicate,nsmul_eq_mul,Nat.cast_sub hh]
  let L := c++([x,x,y]++l)
  let R := c++([x]++r)
  have hL : L.length=m+1 := by simp [L,c,hl]; omega
  have hR : R.length=m+1 := by simp [R,c,hr]; omega
  have hL' : L.sum=u+1/2 := by
    simp only [L,List.sum_append,List.sum_cons,List.sum_nil,hc,hl']
    unfold y
    linarith only [ha]
  have hR' : R.sum=u+1/2 := by
    simp only [R,List.sum_append,List.sum_cons,List.sum_nil,hc,hr']
    linarith only [ha]
  have h₀ := combine (true_row_family L hL hL') (true_row_family R hR hR') hw0
  have h₁ := paired (n := 2*m+1) (by omega) hy hy' hx1 (by unfold y; ring)
  have h₂ : Clears (2*m+1) u (bill 1 c) :=
    fill_repeat (pure_base (by omega) hu hv) _
  apply clear_all h₀
  apply clear_congr (clear_add h₁ (clear_add hf
    (clear_scale h₂ (show 0 ≤ 1+w by linarith))))
  intro g
  unfold L R
  simp only [bill_join]
  have e₁ : bill 1 [x,x,y] g=term 1 x g+(term 1 x g+term 1 y g) := by simp [bill]
  have e₂ : bill 1 [x] g=term 1 x g := by simp [bill]
  rw [e₁,e₂]
  unfold w
  ring

lemma choose_rows (hm : 3 ≤ m) (hk : k=1 ∨ (k=2 ∧ 4 ≤ m))
    (hh : 1 ≤ h) (he : h+k+1=m) (hu : 0 < u) (hu' : u < 1/2)
    (hl : (h:ℝ)*u ≤ 1/2) (hr : 1/2 < ((h:ℝ)+1)*u) :
    Family (2*m+1) u (fun _ => 0) := by
  obtain ⟨d,hd,hd₁,hd₂⟩ := choose_quarter (u := u)
    (show 0 ≤ 1/2-(h:ℝ)*u by linarith) (by linarith)
  apply quarter_rows (x := u+1/2-(h:ℝ)*u-d) hm hk hh he hu hu'
    (by linarith) (by linarith) hd
  ring

lemma end_rows (hm : 2 ≤ m) (hu : 0 < u) (hu' : u ≤ 1/2)
    (he : ((m:ℝ)-1)*u=1/2) : Family (2*m+1) u (fun _ => 0) := by
  let l := List.replicate (m-1) u++[u/2,u/2]
  have hl : l.length=m+1 := by simp [l]; omega
  have hs : l.sum=u+1/2 := by
    simp [l,List.sum_replicate,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ m by omega)]
    linarith only [he]
  have hv : u ≤ 1 := by linarith
  have hc : Clears (2*m+1) u (term 1 (u/2)) := by
    simpa using pure_div (k := 2) (n := 2*m+1) (by decide) (by omega) hu hv
  apply clear_all (true_row_family l hl hs)
  exact fill_join (fill_repeat (pure_base (by omega) hu hv) _)
    (fill_cons hc (fill_cons hc (fill_nil _ _)))

end Belief.Odd
