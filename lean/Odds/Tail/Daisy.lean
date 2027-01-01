import Odds.Tail.Formula
import Odds.Tail.Law
import Odds.Odd.Necessary
import Odds.FiniteLaw

/-!
A Dubins–Pitman daisy with k+1 petals, plus k fully informed agents.
It is calibrated at every prior. Its contact value meets the upper
bound precisely in the branch addressed here.
-/
noncomputable section
namespace Belief.Tail
open Finset MeasureTheory
open scoped MeasureTheory

abbrev World (k : ℕ) := Option (Fin (k+1))
abbrev Agents (k : ℕ) := Fin k ⊕ Fin (k+1)

def truth {k : ℕ} (s : World k) : ℝ := if s=none then 1 else 0
def weight (k : ℕ) (p : ℝ) (s : World k) : ℝ :=
  if s=none then p else (1-p)/((k:ℝ)+1)
def leaf (t : ℝ) {k : ℕ} (s : World k) (j : Fin (k+1)) : ℝ :=
  if s=none ∨ s=some j then t else 0
def row (t : ℝ) {k : ℕ} (s : World k) : Agents k → ℝ :=
  Sum.elim (fun _ => truth s) (leaf t s)

variable {k : ℕ} {p t : ℝ}

lemma card_agents (k : ℕ) : Fintype.card (Agents k)=2*k+1 := by
  simp [Agents]
  omega

lemma weight_nn (hp : UnitInterval p) (s : World k) : 0 ≤ weight k p s := by
  unfold weight
  split
  · exact hp.1
  exact div_nonneg (sub_nonneg.mpr hp.2) (by positivity)

lemma weight_total (k : ℕ) (p : ℝ) : ∑ s, weight k p s=1 := by
  rw [Fintype.sum_option]
  simp [weight,nsmul_eq_mul]
  field_simp
  ring

lemma prior (k : ℕ) (p : ℝ) : ∑ s, weight k p s*truth s=p := by
  rw [Fintype.sum_option]
  simp [truth,weight]

lemma test (hp : 0 ≤ p) (i : Agents k) (g : ℝ → ℝ) :
    ∑ s, weight k p s*(g (row (parameter k p) s i)*(row (parameter k p) s i-truth s))=0 := by
  cases i with
  | inl i => simp [row]
  | inr i =>
    have he (j : Fin (k+1)) : weight k p (some j) *
        (g (row (parameter k p) (some j) (Sum.inr i))*
          (row (parameter k p) (some j) (Sum.inr i)-truth (some j))) =
        if j=i then (1-p)/((k:ℝ)+1)*(g (parameter k p)*parameter k p) else 0 := by
      by_cases hj : j=i <;> simp [row,truth,weight,leaf,hj]
    rw [Fintype.sum_option]
    simp_rw [he]
    simp [row,truth,weight,leaf]
    field_simp
    linarith only [congrArg (fun z : ℝ => g (parameter k p)*z)
      (balance (m := k) (by positivity) hp)]

lemma row_moments (t : ℝ) (s : World k) :
    (∑ i, row t s i)= (if s=none then (k:ℝ)+(k+1)*t else t) ∧
    (∑ i, (row t s i)^2)= (if s=none then (k:ℝ)+(k+1)*t^2 else t^2) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  cases s with
  | none => simp [row,truth,leaf,nsmul_eq_mul]
  | some j =>
    have he (i : Fin (k+1)) : leaf t (some j) i = if i=j then t else 0 := by
      simp [leaf,eq_comm]
    simp [row,truth,he,ite_pow]

lemma scaled_row {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : ι ≃ Agents k) (t : ℝ) (s : World k) :
    (2*(k:ℝ)+1)^2*Odd.variance (fun i => row t s (e i)) =
      if s=none then (k:ℝ)*(k+1)*(1-t)^2 else 2*k*t^2 := by
  have hc : (Fintype.card ι:ℝ)=2*k+1 := by
    rw [Fintype.card_congr e,card_agents]
    push_cast
    rfl
  have hv := variance_eq (fun i => row t s (e i))
  rw [total,hc,Equiv.sum_comp e (row t s),Equiv.sum_comp e (fun j => (row t s j)^2),
    (row_moments t s).1,(row_moments t s).2] at hv
  rw [hv]
  split <;> ring

end Belief.Tail
