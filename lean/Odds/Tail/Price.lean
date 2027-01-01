import Odds.Calibration

/-!
Sharp variance bound for 2m+1 reports, m ≥ 2 and a small prior.
Use m x - f(x) as the price against the error of report x, with
t = (m+1)p/(1+mp) and 2mt ≤ 1.
-/
noncomputable section
namespace Belief.Tail

structure Good (m t : ℝ) : Prop where
  many : 2 ≤ m
  lower : 0 ≤ t
  upper : 2*m*t ≤ 1

abbrev UnitInterval (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1
def f (m t x : ℝ) : ℝ :=
  if x ≤ t then 2*m*t^2-m*t*x+(1-2*m*t)*(t-x)^2 else m*t^3/x
def P (m t x : ℝ) := x*f m t x
def W (m t x : ℝ) := (1-x)*f m t x
def price (m t x : ℝ) := m*x-f m t x
def offContact (m t : ℝ) := 2*m*t^3
def onContact (m t : ℝ) := m*(m+1)*(1-3*t^2+2*t^3)

variable {m t x : ℝ}

lemma many_nn (h : Good m t) : 0 ≤ m := by linarith only [h.many]
lemma quarter (h : Good m t) : t ≤ 1/4 := by
  linarith only [h.upper,mul_le_mul_of_nonneg_right h.many h.lower]

lemma f_low (hx : x ≤ t) :
    f m t x=2*m*t^2-m*t*x+(1-2*m*t)*(t-x)^2 := ite_eq_left hx

lemma f_high (hx : t < x) : f m t x=m*t^3/x := ite_eq_right hx.not_ge

lemma high_identity (h : Good m t) (hx : t ≤ x) : x*f m t x=m*t^3 := by
  rcases hx.eq_or_lt with he|he
  · rw [← he,f_low le_rfl]
    ring
  have hn := ne_of_gt (h.lower.trans_lt he)
  rw [f_high he]
  field_simp

lemma clip (h : Good m t) (x : ℝ) : P m t (min x t)=P m t x := by
  rcases le_total x t with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he,P,P,high_identity h le_rfl,high_identity h he]

lemma f_bound (h : Good m t) (hx : UnitInterval x) : 0 ≤ f m t x ∧ f m t x ≤ 2 := by
  have hn := many_nn h
  have ht := h.lower
  have hq := quarter h
  have hs : m*t^2 ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right h.upper ht,hq]
  rcases le_or_gt x t with hl|hl
  · rw [f_low hl]
    have hc := sub_nonneg.mpr h.upper
    have hu := mul_le_mul_of_nonneg_right
      (show 1-2*m*t ≤ 1 by linarith only [mul_nonneg hn ht]) (sq_nonneg (t-x))
    have hb : (t-x)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith only [hx.1,hq])
    constructor
    · linarith only [mul_nonneg hc (sq_nonneg (t-x)),
        mul_le_mul_of_nonneg_left hl (mul_nonneg hn ht),mul_nonneg hn (sq_nonneg t)]
    linarith only [hu,hb,hs,mul_nonneg (mul_nonneg hn ht) hx.1]
  have hp := ht.trans_lt hl
  rw [f_high hl]
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  linarith only [ht,hl,mul_le_mul_of_nonneg_right hs ht]

lemma price_bound (h : Good m t) (hx : UnitInterval x) : ‖price m t x‖ ≤ m+2 := by
  rw [price,Real.norm_eq_abs]
  have hn := many_nn h
  obtain ⟨ha,hb⟩ := f_bound h hx
  exact abs_le.mpr ⟨by linarith only [hb,hn,mul_nonneg hn hx.1],
    by linarith only [ha,mul_le_mul_of_nonneg_left hx.2 hn]⟩

lemma price_meas (m t : ℝ) : Measurable (price m t) := by
  have hf : Measurable (f m t) := by
    unfold f
    apply Measurable.ite (measurableSet_le measurable_id measurable_const) <;> fun_prop
  exact (measurable_const.mul measurable_id).sub hf

end Belief.Tail
