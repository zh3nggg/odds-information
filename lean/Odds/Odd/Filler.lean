import Odds.Odd.Clear

/-! Finite fillers for the two true rows in the continuous prior region.
Their slot counts are kept explicit to ensure all false rows fit. -/
noncomputable section
namespace Belief.Odd

variable {n k : ℕ} {u x w d : ℝ} {l r : List ℝ}

lemma fill_nil (n : ℕ) (u : ℝ) : Clears n u (bill 1 []) := by
  apply clear_congr (clear_zero n u)
  intro g
  simp [bill]

lemma fill_cons (hx : Clears n u (term 1 x)) (hl : Clears n u (bill 1 l)) :
    Clears n u (bill 1 (x::l)) := by
  apply clear_congr (clear_add hx hl)
  intro g
  simp [bill]

lemma fill_join (hl : Clears n u (bill 1 l)) (hr : Clears n u (bill 1 r)) :
    Clears n u (bill 1 (l++r)) := by
  apply clear_congr (clear_add hl hr)
  intro g
  rw [bill_join]

lemma fill_repeat (hx : Clears n u (term 1 x)) (k : ℕ) :
    Clears n u (bill 1 (List.replicate k x)) := by
  apply clear_congr (clear_scale hx (show 0 ≤ (k:ℝ) by positivity))
  intro g
  rw [bill_repeat]

def Filler (n k : ℕ) (u w d : ℝ) : Prop :=
  ∃ l r : List ℝ, l.length=k ∧ r.length=k+2 ∧ l.sum=d ∧ r.sum=u+d ∧
    Clears n u (fun g => bill 1 l g+w*bill 1 r g)

def Quarter (u d : ℝ) : Prop := d=u/4 ∨ d=u/2 ∨ d=3*u/4 ∨ d=u

lemma simple_fill (h : Clears n u (term 1 (u/2))) (hw : 1 ≤ w)
    (hl : l.length=k) (hs : l.sum=d) (hc : Clears n u (bill 1 l)) :
    Filler n k u w d := by
  refine ⟨l,u/2::u/2::l,hl,by simp [hl],hs,?_,?_⟩
  · simp [hs]
    ring
  exact clear_add hc (clear_scale (fill_cons h (fill_cons h hc)) (by linarith))

lemma special_fill (hn : 4 ≤ n) (hu : 0 < u) (hh : u ≤ 1) (hw : 1 ≤ w) :
    Filler n 1 u w (3*u/4) := by
  let a := 3*u/4
  let b := u/4
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; linarith
  have hb : b < 1 := by unfold b; linarith
  have he : a+b=u := by unfold a b; ring
  have hc := paired (n := n) (by omega) ha ha' hb he
  have hs : ratio a b ≤ 1 := ratio_at_most ha hb (by unfold a b; linarith)
  have he' : Clears n u (term 1 b) := by
    simpa [b] using pure_div (k := 4) (by decide) hn hu hh
  have h₀ := pure_base (n := n) (by omega) hu hh
  have h₁ : Clears n u (term 1 (u/2)) := by
    simpa using pure_div (k := 2) (n := n) (by decide) (by omega) hu hh
  refine ⟨[a],[u,u/2,b],rfl,rfl,by simp [a],by simp [b]; ring,?_⟩
  apply clear_congr (clear_add hc (clear_add
    (clear_scale he' (show 0 ≤ w-ratio a b by linarith))
    (clear_scale (clear_add h₀ h₁) (show 0 ≤ w by linarith))))
  intro g
  simp [bill]
  ring

lemma fillers (hn : 4 ≤ n) (hk : k=1 ∨ (k=2 ∧ 8 ≤ n))
    (hu : 0 < u) (hh : u ≤ 1) (hw : 1 ≤ w) (hd : Quarter u d) :
    Filler n k u w d := by
  have h₀ := pure_base (n := n) (by omega) hu hh
  have h₁ : Clears n u (term 1 (u/2)) := by
    simpa using pure_div (k := 2) (n := n) (by decide) (by omega) hu hh
  have h₂ : Clears n u (term 1 (u/4)) := by
    simpa using pure_div (k := 4) (by decide) hn hu hh
  have e := fill_nil n u
  rcases hk with rfl|⟨rfl,hk⟩
  · rcases hd with rfl|rfl|rfl|rfl
    · exact simple_fill h₁ hw rfl (by simp) (fill_cons h₂ e)
    · exact simple_fill h₁ hw rfl (by simp) (fill_cons h₁ e)
    · exact special_fill hn hu hh hw
    exact simple_fill h₁ hw rfl (by simp) (fill_cons h₀ e)
  have h₃ : Clears n u (term 1 (u/8)) := by
    simpa using pure_div (k := 8) (by decide) hk hu hh
  rcases hd with rfl|rfl|rfl|rfl
  · exact simple_fill h₁ hw rfl (by simp; ring) (fill_cons h₃ (fill_cons h₃ e))
  · exact simple_fill h₁ hw rfl (by simp; ring) (fill_cons h₂ (fill_cons h₂ e))
  · exact simple_fill h₁ hw rfl (by simp; ring) (fill_cons h₁ (fill_cons h₂ e))
  exact simple_fill h₁ hw rfl (by simp) (fill_cons h₁ (fill_cons h₁ e))

end Belief.Odd
