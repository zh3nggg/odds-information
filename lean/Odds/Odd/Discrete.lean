import Odds.Odd.Clear

/-!
For the isolated priors, iterate along the lattice. Each step pairs the
previous unmatched report with its complement to the false-state sum.
-/
noncomputable section
namespace Belief.Odd

variable {m k : ℕ} {u x y p : ℝ}

lemma active_pair (hm : 2 ≤ m) (hu : 0 < u) (hh : u ≤ 1) (he : x+y=u+step m u) :
    Family (2*m+1) u (fun g => term 1 x g+term 1 y g) := by
  let l := List.replicate (m-1) u++[x,y]
  have hl : l.length=m+1 := by simp [l]; omega
  have hs : l.sum=u+1/2 := by
    simp [l,List.sum_replicate,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ m by omega)]
    unfold step at he
    linarith only [he]
  apply remove_cost (true_row_family l hl hs)
    (clear_scale (pure_base (by omega) hu hh) (show 0 ≤ ((m-1:ℕ):ℝ) by positivity))
  intro g
  unfold l
  rw [bill_join,bill_repeat]
  simp [bill,term]
  ring

lemma active (hm : 2 ≤ m) (hu : 0 < u) (hh : u ≤ 1/2) (hd : 0 < step m u)
    (k : ℕ) (hk : 0 < k) (hle : (k:ℝ)*step m u ≤ u) :
    Family (2*m+1) u (term 1 (k*step m u)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      norm_num
      apply remove_cost (active_pair hm hu (by linarith) (x := step m u) (y := u) (by ring))
        (pure_base (by omega) hu (by linarith))
      intro g
      rfl
    push_cast at hle ⊢
    let s := (k:ℝ)*step m u
    have hs : 0 < s := by unfold s; positivity
    have hs' : s < u := by unfold s; linarith only [hle,hd]
    have hy : 0 < u-s := by linarith
    have hy' : u-s < 1 := by linarith
    have hg : s < 1 := by linarith
    have ha := active_pair hm hu (show u ≤ 1 by linarith)
      (x := ((k:ℝ)+1)*step m u) (y := u-s) (by unfold s; ring)
    have hb : Family (2*m+1) u (term 1 s) := ih (by omega) hs'.le
    have hq := combine ha hb (ratio_pos hy hy' hs hg).le
    apply remove_cost hq (paired (by omega) hy hy'.le hg (by ring))
    intro g
    ring

lemma count_cast (m : ℕ) : ((2*m+1:ℕ):ℝ)=count m := by simp [count]

lemma isolated_success (hm : 2 ≤ m) (hk : 0 < k) : Success (2*m+1) (isolated m k) := by
  let p := isolated m k
  let u := count m*p/2
  have ht : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hh : 0 < (m:ℝ)-1 := sub_pos.mpr ht
  have hn := count_pos m
  have hp : 0 < p := by unfold p isolated; positivity
  have hu : 0 < u := by unfold u; positivity
  have he : u=(k:ℝ)*step m u := by
    unfold step u p isolated
    field_simp
    ring
  have hd : 0 < step m u := by
    by_contra! h
    linarith only [he,hu,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k:ℝ) by positivity) h]
  have hl := bound_half hm hu.le hd
  have ha := active hm hu hl.le hd k hk he.ge
  rw [← he] at ha
  unfold Success
  rw [count_cast]
  exact clear_all ha (pure_base (by omega) hu (show u ≤ 1 by linarith))

end Belief.Odd
