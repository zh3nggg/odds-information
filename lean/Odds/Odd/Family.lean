import Odds.Odd.Necessary
import Odds.FiniteLaw

/-!
Finite families of labelled rows. The function F records the total
calibration error against an arbitrary test. A family with F = 0 can
be normalized and cyclically shifted to give posterior beliefs.
-/
noncomputable section
namespace Belief.Odd
open Finset

abbrev Test := ℝ → ℝ
abbrev Cost := Test → ℝ

def term (b x : ℝ) (g : Test) : ℝ := g x*(x-b)
def bill (b : ℝ) (l : List ℝ) (g : Test) : ℝ := (l.map (fun x => term b x g)).sum

def Ready (n : ℕ) (u b : ℝ) (l : List ℝ) : Prop :=
  (b=0 ∨ b=1) ∧ l.length=n ∧ l.sum=u+(n:ℝ)*b/2

def Family (n : ℕ) (u : ℝ) (F : Cost) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (w b : α → ℝ) (l : α → List ℝ),
    (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧ (∀ i, Ready n u (b i) (l i)) ∧
    ∀ g, (∑ i, w i*bill (b i) (l i) g)=F g

def Success (n : ℕ) (p : ℝ) := Family n (n*p/2) (fun _ => 0)

variable {n m : ℕ} {u b p : ℝ} {F H : Cost}

lemma cost_congr (hf : Family n u F) (he : ∀ g, F g=H g) : Family n u H := by
  rw [← funext he]
  exact hf

lemma single_row {l : List ℝ} (h : Ready n u b l) : Family n u (bill b l) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => b,fun _ => l,fun _ => by norm_num,
    by simp,fun _ => h,?_⟩
  intro g
  simp

lemma combine (hf : Family n u F) (hh : Family n u H) {c : ℝ} (hc : 0 ≤ c) :
    Family n u (fun g => F g+c*H g) := by
  obtain ⟨α,_,w,b,l,hn,hp,hr,ht⟩ := hf
  obtain ⟨β,_,v,a,r,hm,hq,hs,hu⟩ := hh
  refine ⟨α ⊕ β,inferInstance, Sum.elim w (fun j => c*v j), Sum.elim b a, Sum.elim l r,
    ?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact hn i
    exact mul_nonneg hc (hm j)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← mul_sum]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hc hq.le)
  · rintro (i|j)
    · exact hr i
    exact hs j
  intro g
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ht, mul_assoc,← mul_sum,hu]

lemma bill_join (b : ℝ) (l r : List ℝ) (g : Test) :
    bill b (l++r) g = bill b l g+bill b r g := by simp [bill]

lemma bill_repeat (b x : ℝ) (k : ℕ) (g : Test) :
    bill b (List.replicate k x) g = k*term b x g := by
  simp [bill,List.sum_replicate,nsmul_eq_mul]

lemma false_row_family (l : List ℝ) (hl : l.length ≤ n) (hs : l.sum = u) :
    Family n u (bill 0 l) := by
  have hr : Ready n u 0 (l++List.replicate (n-l.length) 0) := by
    refine ⟨Or.inl rfl,?_,?_⟩
    · simp
      omega
    simp [hs,List.sum_replicate]
  apply cost_congr (single_row hr)
  intro g
  rw [bill_join,bill_repeat]
  simp [term]

lemma true_row_family (l : List ℝ) (hl : l.length=m+1) (hs : l.sum=u+1/2) :
    Family (2*m+1) u (bill 1 l) := by
  have hr : Ready (2*m+1) u 1 (List.replicate m 1++l) := by
    refine ⟨Or.inr rfl,?_,?_⟩
    · simp [hl]
      omega
    simp [hs,List.sum_replicate,nsmul_eq_mul]
    ring
  apply cost_congr (single_row hr)
  intro g
  rw [bill_join,bill_repeat]
  simp [term]

lemma bill_one (l : List ℝ) (b : ℝ) :
    bill b l (fun _ => 1)=l.sum-(l.length:ℝ)*b := by
  induction l with
  | nil => simp [bill]
  | cons x l ih =>
    simp [bill,term] at ih ⊢
    linarith only [ih]

lemma forced_prior {α : Type} [Fintype α] {w b : α → ℝ} {l : α → List ℝ}
    (hn : 0 < n) (hr : ∀ i, Ready n (n*p/2) (b i) (l i))
    (ht : ∀ g, (∑ i, w i*bill (b i) (l i) g)=0) :
    (∑ i, w i*b i) = (∑ i, w i)*p := by
  have he := ht (fun _ => 1)
  have heq (i : α) : w i*bill (b i) (l i) (fun _ => 1) =
      (n:ℝ)/2*(w i*p-w i*b i) := by
    rw [bill_one,(hr i).2.2,(hr i).2.1]
    ring
  simp_rw [heq] at he
  rw [← mul_sum,sum_sub_distrib,← sum_mul] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))).symm

lemma pad (hn : 0 < n) (hs : Success n p) : Success (n+2) p := by
  obtain ⟨α,_,w,b,l,h₀,h₁,hr,ht⟩ := hs
  have he := forced_prior hn hr ht
  refine ⟨α,inferInstance,w,b,fun i => l i++[b i,p],h₀,h₁,?_,?_⟩
  · intro i
    refine ⟨(hr i).1,?_,?_⟩
    · simp [(hr i).2.1]
    simp [(hr i).2.2]
    ring
  intro g
  have hx (i : α) : w i*bill (b i) (l i++[b i,p]) g =
      w i*bill (b i) (l i) g+g p*(w i*p-w i*b i) := by
    rw [bill_join]
    simp [bill,term]
    ring
  simp_rw [hx]
  rw [sum_add_distrib,ht,← mul_sum,sum_sub_distrib,← sum_mul,he]
  ring

lemma mirror_success (hs : Success n (1-p)) : Success n p := by
  obtain ⟨α,_,w,b,l,h₀,h₁,hr,ht⟩ := hs
  refine ⟨α,inferInstance,w,fun i => 1-b i,fun i => (l i).map (fun x => 1-x),h₀,h₁,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · rcases (hr i).1 with h|h <;> simp [h]
    · simp [(hr i).2.1]
    have he (r : List ℝ) : (r.map (fun x => 1-x)).sum=(r.length:ℝ)-r.sum := by
      induction r with
      | nil => simp
      | cons x t ih => simp [ih]; ring
    rw [he,(hr i).2.1,(hr i).2.2]
    ring
  intro g
  apply Eq.trans _ (ht (fun x => -g (1-x)))
  apply sum_congr rfl
  intro i _
  unfold bill
  rw [List.map_map]
  have he : (fun x => term (1-b i) x g) ∘ (fun x => 1-x) =
      (fun x => term (b i) x (fun y => -g (1-y))) := by
    funext x
    simp [term]
    ring
  rw [he]

end Belief.Odd
