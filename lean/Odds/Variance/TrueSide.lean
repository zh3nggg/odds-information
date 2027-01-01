import Odds.Variance.Pair

/-! The true state. The estimate for two reports suffices except in a
central triangle of the cube. There a single quadratic comparison works. -/
noncomputable section
namespace Belief.Polar

variable {t x y z r : ℝ}

private lemma w_merge (ht : Small t) (hy : InUnit y) (hz : InUnit z)
    (h : r = y+z-1) (hr : 0 < r) (ha : t ≤ r) :
    W t r ≤ (1-y)*(1-z)+W t y+W t z := by
  have yr : r ≤ y := by linarith only [h,hz.2]
  have zr : r ≤ z := by linarith only [h,hy.2]
  have hy0 := hr.trans_le yr
  have hz0 := hr.trans_le zr
  have he := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hz.2)
  have hc : t^3*(1+r) ≤ r*y*z := by
    have hu : t*(1+r) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_left (yr.trans hy.2) ht.1,ht.2]
    have hb : r ≤ y*z := by linarith only [h,he]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t),
      pow_le_pow_left₀ ht.1 ha 2,mul_le_mul_of_nonneg_left hb hr.le]
  apply le_of_mul_le_mul_left _ (show 0 < r*y*z by positivity)
  have hu := mul_le_mul_of_nonneg_right hc he
  have e₁ := congrArg (fun a : ℝ => y*z*a) (W_high ht ha)
  have e₂ := congrArg (fun a : ℝ => r*z*a) (W_high ht (ha.trans yr))
  have e₃ := congrArg (fun a : ℝ => r*y*a) (W_high ht (ha.trans zr))
  subst r
  linarith only [hu,e₁,e₂,e₃]

private lemma middle (ht : Small t) (hx : InUnit x) (hy : InUnit y) (hz : InUnit z)
    (hxy : x ≤ y) (hyz : y ≤ z) (hl : 1 ≤ x+y) (hr : y+z-1 ≤ t) :
    D t ≤ (1-x)*(1-y)*(1-z)+x*y*z+W t x+W t y+W t z := by
  have hc : (1-x-(1-y)-(1-z))^2 ≤ 4*(1-y)*(1-z) := by
    have hl' : -(1-z) ≤ 1-x-(1-y)-(1-z) := by linarith only [hxy]
    have hu' : 1-x-(1-y)-(1-z) ≤ 1-z := by linarith only [ht.2,hl,hr]
    have he := mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hl')
    linarith only [he,mul_le_mul_of_nonneg_right (show 1-z ≤ 1-y by linarith only [hyz])
      (sub_nonneg.mpr hz.2),sq_nonneg (1-z)]
  have he := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-2*t by linarith only [ht.2])
  have hs := mul_nonneg (show 0 ≤ 1+2*t by linarith only [ht.1])
    (sq_nonneg ((1-x)+(1-y)+(1-z)-2*(1-t)))
  have hb : D t ≤ (1-x)*(1-y)*(1-z)+x*y*z+W₀ t x+W₀ t y+W₀ t z := by
    unfold D W₀
    linarith only [he,hs]
  linarith only [hb,W_ge ht hx,W_ge ht hy,W_ge ht hz]

private lemma ordered (ht : Small t) (hx : InUnit x) (hy : InUnit y) (hz : InUnit z)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    D t ≤ (1-x)*(1-y)*(1-z)+x*y*z+W t x+W t y+W t z := by
  rcases le_or_gt (x+y) 1 with h|h
  · have hu := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)
    linarith only [pair ht hx hy,W_nn ht hz,hu]
  rcases le_total (y+z-1) t with he|he
  · exact middle ht hx hy hz hxy hyz h.le he
  have hr : 0 < y+z-1 := by linarith only [h,hxy,hyz]
  have hd : InUnit (y+z-1) := ⟨hr.le,by linarith only [hy.2,hz.2]⟩
  linarith only [pair ht hx hd,w_merge ht hy hz rfl hr he]

lemma true_side (ht : Small t) (hx : InUnit x) (hy : InUnit y) (hz : InUnit z) :
    D t ≤ (1-x)*(1-y)*(1-z)+x*y*z+W t x+W t y+W t z := by
  rcases le_total x y with ha|ha
  · rcases le_total y z with hb|hb
    · exact ordered ht hx hy hz ha hb
    rcases le_total x z with hc|hc
    · linarith only [ordered ht hx hz hy hc hb]
    linarith only [ordered ht hz hx hy hc ha]
  rcases le_total x z with hb|hb
  · linarith only [ordered ht hy hx hz ha hb]
  rcases le_total y z with hc|hc
  · linarith only [ordered ht hy hz hx hc hb]
  linarith only [ordered ht hz hy hx hc ha]

end Belief.Polar
