import Odds.Variance.Price

/-! The false state. Clip the reports at t, then separate on their sum. -/
noncomputable section
namespace Belief.Polar

variable {t x y z T Z : ℝ}

private lemma budget (ht : Small t) (hT0 : 0 ≤ T) (hT : T ≤ t) (hZ : 0 ≤ Z) (hb : 3*Z ≤ t^2) :
    0 ≤ (t-(1-2*t)*T)*(t-T)^2+(1-2*t)*(1-4*t+8*T/3)*Z := by
  obtain ⟨h0,h1⟩ := ht
  have hc : 0 ≤ 1-2*t := by linarith
  have ha : 2*t^2 ≤ t-(1-2*t)*T := by
    linarith only [mul_le_mul_of_nonneg_left hT hc]
  have hbase := mul_le_mul_of_nonneg_right ha (sq_nonneg (t-T))
  by_cases h : t ≤ 1/4
  · have hl : 0 ≤ 1-4*t+8*T/3 := by linarith
    linarith only [hbase,mul_nonneg (mul_nonneg hc hl) hZ,
      mul_nonneg (sq_nonneg t) (sq_nonneg (t-T))]
  have hp : 0 < t := by linarith
  have aux : (2*t-8*T/3)*Z ≤ 8/9*t*(t-T)^2 := by
    apply le_of_mul_le_mul_left _ hp
    have hu : t*(2*t-8*T/3) ≤ 8/3*(t-T)^2 := by
      linarith only [sq_nonneg (T-t/2)]
    linarith only [mul_le_mul_of_nonneg_right hu hZ,
      mul_le_mul_of_nonneg_left hb (sq_nonneg (t-T))]
  have hl : 0 ≤ (1-2*t)*((1-4*t+8*T/3)+(2*t-8*T/3))*Z :=
    mul_nonneg (mul_nonneg hc (by linarith)) hZ
  have hn : 0 ≤ 2*t^2-(1-2*t)*(8/9*t) := by nlinarith
  linarith only [hbase,hl,mul_le_mul_of_nonneg_left aux hc,
    mul_nonneg hn (sq_nonneg (t-T))]

private lemma cross (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : Small t)
    (hs : x+y+z ≤ t) :
    0 ≤ t*(x+y+z-t)^2+(1-2*t)*(x*y+y*z+z*x
      -(x*(t-x)^2+y*(t-y)^2+z*(t-z)^2)) := by
  have hn : 0 ≤ x+y+z := by positivity
  have hp : 0 ≤ x*y+y*z+z*x := by positivity
  have hu : 3*(x*y+y*z+z*x) ≤ t^2 := by
    linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x),
      pow_le_pow_left₀ hn hs 2]
  have ha : 9*x*y*z ≤ (x+y+z)*(x*y+y*z+z*x) := by
    linarith only [mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
      mul_nonneg hz (sq_nonneg (x-y))]
  linarith only [budget ht hn hs hp hu,mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 1-2*t by linarith only [ht.2])]

private lemma part (hx : 0 ≤ x) (htx : x ≤ t) (hs : t ≤ x+y+z) :
    x*(t-x)^2 ≤ t*x*(y+z) := by
  have hu : (t-x)*(t-x) ≤ t*(y+z) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hu hx]

lemma false_clipped (ht : Small t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (htx : x ≤ t) (hty : y ≤ t) (htz : z ≤ t) :
    P t x+P t y+P t z ≤ t^3+x*y+y*z+z*x := by
  rw [P_low htx,P_low hty,P_low htz]
  rcases le_total (x+y+z) t with hs|hs
  · linarith only [cross hx hy hz ht hs]
  have hc : 0 ≤ 1-2*t := by linarith only [ht.2]
  have hp : 0 ≤ x*y+y*z+z*x := by positivity
  have hu : x*(t-x)^2+y*(t-y)^2+z*(t-z)^2 ≤ x*y+y*z+z*x := by
    linarith only [part hx htx hs,part (y := z) (z := x) hy hty (by linarith only [hs]),
      part (y := x) (z := y) hz htz (by linarith only [hs]),mul_nonneg hc hp]
  linarith only [mul_le_mul_of_nonneg_left hu hc,mul_nonneg ht.1 (sq_nonneg (x+y+z-t))]

lemma false_side (ht : Small t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    P t x+P t y+P t z ≤ t^3+x*y+y*z+z*x := by
  have h := false_clipped ht (le_min hx ht.1) (le_min hy ht.1) (le_min hz ht.1)
    (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
  rw [P_clip ht,P_clip ht,P_clip ht] at h
  have cross_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min a t*min b t ≤ a*b :=
    mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hb ht.1) ha
  linarith only [h,cross_le hx hy,cross_le hy hz,cross_le hz hx]

end Belief.Polar
