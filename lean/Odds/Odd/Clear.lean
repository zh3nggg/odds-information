import Odds.Odd.Family

/-!
A cost can be cleared if adding nonnegative weights of false rows
cancels it. The cone operations let different slots of the same row
be balanced separately, even when some reports coincide.
-/
noncomputable section
namespace Belief.Odd

def Clears (n : ℕ) (u : ℝ) (P : Cost) : Prop :=
  ∀ (F : Cost) (c : ℝ), 0 ≤ c → Family n u F → Family n u (fun g => F g-c*P g)

variable {n k : ℕ} {u x y : ℝ} {F P Q : Cost}

lemma clear_congr (hp : Clears n u P) (he : ∀ g, P g=Q g) : Clears n u Q := by
  rw [← funext he]
  exact hp

lemma clear_add (hp : Clears n u P) (hq : Clears n u Q) :
    Clears n u (fun g => P g+Q g) := by
  intro F c hc h
  apply cost_congr (hq _ c hc (hp _ c hc h))
  intro g
  ring

lemma clear_scale (hp : Clears n u P) {a : ℝ} (ha : 0 ≤ a) :
    Clears n u (fun g => a*P g) := by
  intro F c hc h
  apply cost_congr (hp _ (c*a) (mul_nonneg hc ha) h)
  intro g
  ring

lemma clear_zero (n : ℕ) (u : ℝ) : Clears n u (fun _ => 0) := by
  intro F c _ h
  simpa using h

lemma remove_cost (h : Family n u F) (hp : Clears n u P)
    (he : ∀ g, F g=Q g+P g) : Family n u Q := by
  apply cost_congr (hp _ 1 (by norm_num) h)
  intro g
  rw [he]
  ring

lemma clear_all (h : Family n u F) (hp : Clears n u F) : Family n u (fun _ => 0) :=
  remove_cost h hp (by intro g; ring)

lemma clear_by_row (l : List ℝ) (hl : l.length ≤ n) (hs : l.sum = u)
    {w : ℝ} (hw : 0 ≤ w) (he : ∀ g, P g+w*bill 0 l g=0) :
    Clears n u P := by
  intro F c hc h
  apply cost_congr (combine h (false_row_family l hl hs) (mul_nonneg hc hw))
  intro g
  linarith only [congrArg (fun a : ℝ => c*a) (he g)]

lemma pure_point (hk : k ≤ n) (hu : 0 < u) (hx : x ≤ 1) (he : (k:ℝ)*x=u) :
    Clears n u (term 1 x) := by
  apply clear_by_row (List.replicate k x) (by simpa using hk) (by simpa [List.sum_replicate,nsmul_eq_mul] using he)
    (div_nonneg (sub_nonneg.mpr hx) hu.le)
  intro g
  rw [bill_repeat]
  unfold term
  field_simp
  linarith only [congrArg (fun z : ℝ => g x*(x-1)*z) he]

lemma pure_base (hn : 1 ≤ n) (hu : 0 < u) (hu' : u ≤ 1) : Clears n u (term 1 u) :=
  pure_point hn hu hu' (by simp)

lemma pure_div (hk : 0 < k) (hkn : k ≤ n) (hu : 0 < u) (hu' : u ≤ 1) :
    Clears n u (term 1 (u/k)) := by
  have hn : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply pure_point hkn hu
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  field_simp

def ratio (x y : ℝ) : ℝ := (1-x)*y/(x*(1-y))

lemma ratio_pos (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    0 < ratio x y :=
  div_pos (mul_pos (sub_pos.mpr hx') hy) (mul_pos hx (sub_pos.mpr hy'))

lemma ratio_at_least (hx : 0 < x) (hy : y < 1) (h : 3*x ≤ y) :
    3 ≤ ratio x y := by
  rw [ratio,le_div_iff₀ (mul_pos hx (sub_pos.mpr hy))]
  nlinarith only [h,hx]

lemma ratio_at_most (hx : 0 < x) (hy : y < 1) (h : y ≤ x) :
    ratio x y ≤ 1 := by
  rw [ratio,div_le_iff₀ (mul_pos hx (sub_pos.mpr hy))]
  linarith only [h]

lemma paired (hn : 2 ≤ n) (hx : 0 < x) (hx' : x ≤ 1) (hy : y < 1)
    (he : x+y=u) : Clears n u (fun g => term 1 x g+ratio x y*term 1 y g) := by
  apply clear_by_row [x,y] (by simpa using hn) (by simpa using he)
    (div_nonneg (sub_nonneg.mpr hx') hx.le)
  intro g
  have h : 0 < 1-y := sub_pos.mpr hy
  simp [bill,term,ratio]
  field_simp
  ring

end Belief.Odd
