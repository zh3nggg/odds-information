import Odds.Tail.Price

/-! Charges for the upper m and lower m+1 ranks on a true row. -/
noncomputable section
namespace Belief.Tail

def a (m t : ℝ) : ℝ := (m+1)*t
def upperPart (m t x : ℝ) : ℝ := (1-x)*(1+x-2*a m t+2*f m t x)
def lowerPart (m t x : ℝ) : ℝ :=
  2*W m t x-2*m*t^2*(1-t)+2*m*t*(x-t)-(x-t)^2

variable {m t x v : ℝ}

lemma a_le (h : Good m t) : a m t ≤ 2*m*t := by
  unfold a
  linarith only [mul_le_mul_of_nonneg_right h.many h.lower,h.lower]

lemma upper_nn (h : Good m t) (hx : UnitInterval x) : 0 ≤ upperPart m t x := by
  have hc := sub_nonneg.mpr h.upper
  have hq := quarter h
  apply mul_nonneg (sub_nonneg.mpr hx.2)
  unfold a
  rcases le_or_gt x t with hl|hl
  · rw [f_low hl]
    have hn : 0 ≤ 1-2*t+x+2*(t-x)^2 := by linarith only [hx.1,hq,sq_nonneg (t-x)]
    linarith only [mul_nonneg hc hn]
  apply nonneg_of_mul_nonneg_right _ (h.lower.trans_lt hl)
  have hn : 0 ≤ x-t^2 := by nlinarith only [h.lower,hq,hl]
  linarith only [mul_nonneg hc hn,sq_nonneg (x-t),high_identity h hl.le]

lemma upper_high (h : Good m t) (hx : UnitInterval x) (hv : v ≤ x) :
    2*(v-a m t)*(1-x) ≤ upperPart m t x := by
  have he := (f_bound h hx).1
  rw [upperPart, mul_comm (1-x)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx.2)
  linarith only [he,hx.2,hv]

lemma lower_high (h : Good m t) (hl : t ≤ x) :
    x*lowerPart m t x=(2*m*t-x)*(x-t)^2 := by
  unfold lowerPart W
  linarith only [congrArg (fun z : ℝ => (1-x)*z) (high_identity h hl)]

lemma lower_nn (h : Good m t) (hx : x ≤ 2*m*t) : 0 ≤ lowerPart m t x := by
  rcases le_or_gt x t with hl|hl
  · rw [lowerPart,W,f_low hl]
    have hc := sub_nonneg.mpr h.upper
    have hh : 0 ≤ 1-2*x := by linarith only [hl,quarter h]
    linarith only [mul_nonneg (mul_nonneg hc hh) (sq_nonneg (x-t))]
  apply nonneg_of_mul_nonneg_right _ (h.lower.trans_lt hl)
  rw [lower_high h hl.le]
  exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)

lemma lower_residual (h : Good m t) (hx : 2*m*t < x) :
    -(x-a m t)^2 ≤ lowerPart m t x := by
  have hm := many_nn h
  have ht := h.lower
  have hv : t ≤ 2*m*t := by
    linarith only [mul_le_mul_of_nonneg_right h.many h.lower,h.lower]
  have hp := ht.trans_lt (hv.trans_lt hx)
  apply le_of_mul_le_mul_left _ hp
  rw [lower_high h (hv.trans hx.le),a]
  have he := mul_nonneg (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr h.many))
    (sq_nonneg t)) hp.le
  linarith only [he,mul_nonneg hm (pow_nonneg ht 3)]

lemma lower_max (h : Good m t) (hx : 2*m*t < x) :
    -(x-a m t)*(x-a m t) ≤ lowerPart m t x := by
  linarith only [lower_residual h hx]

lemma lower_other (h : Good m t) (hx : UnitInterval x) (hv : 2*m*t < v) (hle : x ≤ v) :
    -(v-a m t)*x ≤ lowerPart m t x := by
  have hz : 0 ≤ v-a m t := by linarith only [hv,a_le h]
  rcases le_or_gt x (2*m*t) with hl|hl
  · linarith only [lower_nn h hl,mul_nonneg hz hx.1]
  have ha : 0 ≤ a m t := mul_nonneg (by linarith only [h.many]) h.lower
  have hu : (x-a m t)*(x-a m t) ≤ (v-a m t)*x :=
    mul_le_mul (by linarith) (by linarith) (by linarith only [hl,a_le h]) hz
  linarith only [lower_residual h hl,hu]

end Belief.Tail
