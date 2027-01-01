import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Scalar prices for maximizing the variance of three posterior beliefs.
The low-prior regime uses t = 2 p / (1 + p), between zero and one half.
-/
noncomputable section
namespace Belief.Polar

abbrev Small (t : ℝ) := t ∈ Set.Icc (0:ℝ) (1/2)
abbrev InUnit (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1

def quad (x y z : ℝ) : ℝ := x^2+y^2+z^2-x*y-y*z-z*x
def D (t : ℝ) : ℝ := 3*t^2-2*t^3
def f (t x : ℝ) : ℝ :=
  if x ≤ t then t^2+t*(t-x)+(1-2*t)*(t-x)^2 else t^3/x
def P (t x : ℝ) : ℝ := x*f t x
def W (t x : ℝ) : ℝ := (1-x)*f t x
def W₀ (t x : ℝ) : ℝ := t*(1-x)^2+(2*t^2-t)*(1-x)

variable {t x : ℝ}

lemma f_low (hx : x ≤ t) : f t x = t^2+t*(t-x)+(1-2*t)*(t-x)^2 := ite_eq_left hx
lemma f_high (hx : t < x) : f t x = t^3/x := ite_eq_right hx.not_ge

lemma f_bound (ht : Small t) (hx : InUnit x) : InUnit (f t x) := by
  obtain ⟨h0,h1⟩ := ht
  by_cases h : x ≤ t
  · rw [f_low h]
    have hc : 0 ≤ 1-2*t := by linarith
    have hu : 0 ≤ t-x := by linarith
    refine ⟨by positivity,?_⟩
    have he := mul_le_mul_of_nonneg_right (show 1-2*t ≤ 1 by linarith) (sq_nonneg (t-x))
    nlinarith [hx.1]
  rw [f_high (lt_of_not_ge h)]
  have hpos : 0 < x := by linarith
  refine ⟨by positivity, (div_le_iff₀ hpos).mpr ?_⟩
  nlinarith [pow_le_of_le_one h0 (show t ≤ 1 by linarith) (by decide : (3:ℕ) ≠ 0)]

lemma P_low (hx : x ≤ t) :
    P t x = 2*t^2*x-t*x^2+(1-2*t)*x*(t-x)^2 := by
  rw [P,f_low hx]
  ring

lemma P_high (ht : Small t) (hx : t ≤ x) : P t x = t^3 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [P_low le_rfl]
    ring
  have hn := ne_of_gt (ht.1.trans_lt h)
  rw [P,f_high h]
  field_simp

lemma P_clip (ht : Small t) (x : ℝ) : P t (min x t) = P t x := by
  rcases le_total x t with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,P_high ht le_rfl,P_high ht h]

lemma W_nn (ht : Small t) (hx : InUnit x) : 0 ≤ W t x :=
  mul_nonneg (sub_nonneg.mpr hx.2) (f_bound ht hx).1

lemma W_low (hx : x ≤ t) :
    W t x = t^2*(1-t)-t*(x-t)+(1-t-(1-2*t)*x)*(x-t)^2 := by
  rw [W,f_low hx]
  ring

lemma W_high (ht : Small t) (hx : t ≤ x) : x*W t x = t^3*(1-x) := by
  calc
    _ = P t x*(1-x) := by unfold W P; ring
    _ = _ := by rw [P_high ht hx]

lemma W_ge (ht : Small t) (hx : InUnit x) : W₀ t x ≤ W t x := by
  have hu := sub_nonneg.mpr hx.2
  obtain ⟨h0,h1⟩ := ht
  rcases le_total x t with h|h
  · rw [W_low h, W₀]
    linarith only [mul_nonneg (mul_nonneg (show 0 ≤ 1-2*t by linarith) hu) (sq_nonneg (t-x))]
  by_cases hpos : 0 < x
  · apply le_of_mul_le_mul_left _ hpos
    rw [W_high ⟨h0,h1⟩ h,W₀]
    linarith only [mul_nonneg (mul_nonneg h0 hu) (sq_nonneg (t-x))]
  have e : x=t := by linarith
  rw [W_low e.le, W₀, e]
  exact le_of_eq (by ring)

end Belief.Polar
