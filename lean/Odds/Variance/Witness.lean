import Odds.Variance.Table

/-!
Sharp tables. Near an endpoint we use the cyclic symmetrization of
Dubins and Pitman's two-petal daisy plus a fully informed agent.
For middle priors all four rows satisfy 2 * avg = prior + truth.
-/
noncomputable section
namespace Belief.Polar
open Finset

def vec (x y z : ℝ) : Vec := fun i => if i=0 then x else if i=1 then y else z

lemma wages_vec (x y z b : ℝ) (g : ℝ → ℝ) :
    wages g b (vec x y z) = g x*(x-b)+g y*(y-b)+g z*(z-b) := by
  simp [wages,vec,Fin.sum_univ_succ]
  ring

lemma score_vec (x y z : ℝ) : score (vec x y z) = 2/9*quad x y z := by
  rw [score_eq]
  norm_num [vec]

variable {p : ℝ}

def tail_table (hp : 0 ≤ p) (hu : p ≤ 1/3) : Table Bool p (tail p) where
  w := fun s => if s then p else 1-p
  b := fun s => if s then 1 else 0
  r := fun s => if s then vec 1 (param p) (param p) else vec (param p) 0 0
  lower := by intro s; split <;> linarith
  total := by simp
  binary := by intro s; cases s <;> simp
  prior := by simp
  test := by
    intro g
    simp [wages_vec]
    linarith only [congrArg (fun a : ℝ => g (param p)*a) (param_ok hp hu).2]
  profit := by
    simp [score_vec,tail,quad]
    linarith only [congrArg (fun a : ℝ => param p*a) (param_ok hp hu).2]

def middle_w (u l : ℝ) (s : Bool × Bool) :=
  if s.2 then 2*u*(1-l)/3 else if s.1 then 2*u*l/3 else 2*(1-u)*(1-l)/3

def middle_r (u l : ℝ) (s : Bool × Bool) : Vec :=
  if s.1 then (if s.2 then vec 1 u (1/2) else vec 1 1 l)
  else (if s.2 then vec (1/2) l 0 else vec u 0 0)

def middle_table (hl : 1/3 ≤ p) (hu : p ≤ 2/3) : Table (Bool × Bool) p (p*(1-p)/4) where
  w := middle_w (3*p/2) (3*p/2-1/2)
  b := fun s => if s.1 then 1 else 0
  r := middle_r (3*p/2) (3*p/2-1/2)
  lower := by
    intro s
    have h₀ : 0 ≤ 3*p/2 := by linarith
    have h₁ : 0 ≤ 3*p/2-1/2 := by linarith
    have h₂ : 0 ≤ 1-3*p/2 := by linarith
    have h₃ : 0 ≤ 1-(3*p/2-1/2) := by linarith
    unfold middle_w
    split_ifs <;> positivity
  total := by simp [Fintype.sum_prod_type,middle_w]; ring
  binary := by intro s; split <;> simp
  prior := by simp [Fintype.sum_prod_type,middle_w]; ring
  test := by
    intro g
    simp [Fintype.sum_prod_type,middle_w,middle_r,wages_vec]
    ring
  profit := by
    simp [Fintype.sum_prod_type,middle_w,middle_r,score_vec,quad]
    ring

theorem attained (hp : InUnit p) : value p ∈ possible p := by
  unfold value
  split_ifs with h h'
  · exact realised (tail_table hp.1 h)
  · exact realised (middle_table (le_of_not_ge h) h')
  exact realised (complement (tail_table (flip_mem hp).1 (by linarith)))

end Belief.Polar
