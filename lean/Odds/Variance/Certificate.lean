import Odds.Variance.FalseSide
import Odds.Variance.TrueSide
import Odds.Calibration

/-!
Scalar bounds for the population variance of three reports. A certificate
has a constant for each truth value and a bounded measurable price paid
against each report's forecast error.
-/
noncomputable section
namespace Belief.Polar
open Finset

abbrev Agent := Fin 3
abbrev Vec := Agent → ℝ

def avg (r : Vec) : ℝ := (∑ i, r i)/3
def score (r : Vec) : ℝ := (∑ i, (r i-avg r)^2)/3
def flip (r : Vec) : Vec := fun i => 1-r i
def wages (g : ℝ → ℝ) (b : ℝ) (r : Vec) : ℝ := ∑ i, g (r i)*(r i-b)

def Certified (p V : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (C a d : ℝ), Measurable g ∧ (∀ x, InUnit x → ‖g x‖ ≤ C) ∧
    a+(d-a)*p = V ∧ ∀ (b : ℝ) (r : Vec), (b=0 ∨ b=1) → (∀ i, InUnit (r i)) →
      score r ≤ a+(d-a)*b+wages g b r

def param (p : ℝ) := 2*p/(1+p)
def tail (p : ℝ) := 2*p*(1-(param p)^2)/9
def value (p : ℝ) := if p ≤ 1/3 then tail p else if p ≤ 2/3 then p*(1-p)/4 else tail (1-p)

lemma score_eq (r : Vec) : score r = 2/9*quad (r 0) (r 1) (r 2) := by
  simp [score,avg,quad,Fin.sum_univ_succ]
  ring

lemma score_flip (r : Vec) : score (flip r) = score r := by
  rw [score_eq, score_eq]
  unfold quad flip
  ring

lemma wages_flip (g : ℝ → ℝ) (b : ℝ) (r : Vec) :
    wages g (1-b) (flip r) = wages (fun x => -g (1-x)) b r := by
  apply sum_congr rfl
  intro i _
  unfold flip
  ring

lemma flip_mem {x : ℝ} (hx : InUnit x) : InUnit (1-x) :=
  ⟨by linarith only [hx.2],by linarith only [hx.1]⟩

lemma mirror {p V : ℝ} (h : Certified (1-p) V) : Certified p V := by
  obtain ⟨g,C,a,d,hg,hC,he,hb⟩ := h
  refine ⟨fun x => -g (1-x),C,d,a, (hg.comp (measurable_const.sub measurable_id)).neg,
    fun x hx => ?_,by linarith only [he],?_⟩
  · rw [norm_neg]
    exact hC _ (flip_mem hx)
  intro b r hv hu
  have hh : 1-b=0 ∨ 1-b=1 := by rcases hv with rfl|rfl <;> simp
  have hs := hb _ (flip r) hh (fun i => flip_mem (hu i))
  rw [wages_flip,score_flip] at hs
  linarith only [hs]

lemma param_ok {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/3) :
    Small (param p) ∧ (1+p)*param p = 2*p := by
  have hd : 0 < 1+p := by linarith
  unfold param
  refine ⟨⟨by positivity, (div_le_iff₀ hd).mpr (by linarith)⟩,?_⟩
  field_simp

lemma f_meas (t : ℝ) : Measurable (f t) := by
  unfold f
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) <;> fun_prop

lemma tail_cert {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/3) : Certified p (tail p) := by
  let t := param p
  obtain ⟨ht,he⟩ : Small t ∧ (1+p)*t=2*p := param_ok hp hu
  refine ⟨fun x => 2/9*(x-f t x),1,2/9*t^3,2/9*(1-D t),?_,?_,?_,?_⟩
  · exact measurable_const.mul (measurable_id.sub (f_meas t))
  · intro x hx
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    have hc := f_bound ht hx
    constructor <;> linarith only [hx.1,hx.2,hc.1,hc.2]
  · change 2/9*t^3+(2/9*(1-D t)-2/9*t^3)*p=2*p*(1-t^2)/9
    unfold D
    linarith only [congrArg (fun a : ℝ => a*t^2) he]
  intro b r hb hr
  rw [score_eq]
  unfold quad
  simp only [wages,Fin.sum_univ_succ]
  rcases hb with rfl|rfl
  · have hh := false_side ht (hr 0).1 (hr 1).1 (hr 2).1
    unfold P at hh
    norm_num at *
    linarith only [hh]
  have hh := true_side ht (hr 0) (hr 1) (hr 2)
  unfold W at hh
  norm_num at *
  linarith only [hh]

lemma central_identity {p b : ℝ} (hb : b=0 ∨ b=1) (r : Vec) :
    score r+(2*avg r-p-b)^2/4 =
      p^2/4+((1-p)^2/4-p^2/4)*b+wages (fun x => (x-p)/3) b r := by
  simp [score,avg,wages,Fin.sum_univ_succ]
  rcases hb with rfl|rfl <;> ring

lemma universal_cert (p : ℝ) : Certified p (p*(1-p)/4) := by
  refine ⟨fun x => (x-p)/3,1+|p|,p^2/4,(1-p)^2/4,by fun_prop,?_,by ring,?_⟩
  · intro x hx
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith only [hx.1,hx.2,le_abs_self p,neg_le_abs p]
  intro b r hb _
  rw [← central_identity hb]
  exact le_add_of_nonneg_right (by positivity)

theorem certified {p : ℝ} (hp : InUnit p) : Certified p (value p) := by
  unfold value
  split_ifs with h h'
  · exact tail_cert hp.1 h
  · exact universal_cert p
  exact mirror (tail_cert (flip_mem hp).1 (by linarith))

end Belief.Polar
