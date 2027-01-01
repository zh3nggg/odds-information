import Odds.Variance.Price

/-! The two reports left after one true report is set to one. -/
noncomputable section
namespace Belief.Polar

variable {t x y : ℝ}

private lemma w_tangent (ht : Small t) (hx : t ≤ x) :
    t^2*(1-t)-t*(x-t) ≤ W t x := by
  rcases hx.eq_or_lt with h|h
  · rw [W_low h.ge,h]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (ht.1.trans_lt h)
  rw [W_high ht hx]
  linarith only [mul_nonneg ht.1 (sq_nonneg (x-t))]

private lemma w_close (ht : Small t) (hx : x ≤ 2*t) :
    t^2*(1-t)-t*(x-t)+(x-t)^2/2 ≤ W t x := by
  rcases le_or_gt x t with h|h
  · rw [W_low h]
    have hc : 1/2 ≤ 1-t-(1-2*t)*x := by
      linarith only [mul_nonneg (show 0 ≤ 1-2*t by linarith only [ht.2])
        (show 0 ≤ 1/2-x by linarith only [ht.2,h])]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (x-t))]
  apply le_of_mul_le_mul_left _ (ht.1.trans_lt h)
  rw [W_high ht h.le]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (x-t))]

private lemma pair_far (ht : Small t) (hx : InUnit x) (hy : InUnit y)
    (hl : x ≤ t) (hr : 2*t ≤ y) :
    D t ≤ x*y+W t x+W t y := by
  have hn := ht.1
  have h := hx.1
  have hh : t ≤ y := by linarith
  by_cases hp : 0 < y
  · have hu : 0 ≤ t-x*y := by
      linarith only [mul_le_mul_of_nonneg_left hy.2 h,hl]
    have hv : 0 ≤ y-t-y*(t-x)^2 := by
      have ha : (t-x)^2 ≤ t := by nlinarith [ht.2]
      linarith only [mul_le_mul_of_nonneg_right hy.2 (sq_nonneg (t-x)),ha,hr]
    have h₁ := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hy.2)) (sq_nonneg (t-x))
    have h₂ := mul_nonneg h (add_nonneg
      (mul_nonneg (show 0 ≤ (y-t)-t by linarith) hv) (mul_nonneg h (sub_nonneg.mpr hh)))
    apply le_of_mul_le_mul_left _ hp
    rw [D,W_low hl]
    linarith only [h₁,h₂,W_high ht hh]
  have e : y=0 := by linarith only [hy.1,hp]
  have f0 : t=0 := by linarith
  have g : x=0 := by linarith
  rw [e,f0,g,D,W_low le_rfl]
  norm_num

lemma pair (ht : Small t) (hx : InUnit x) (hy : InUnit y) :
    D t ≤ x*y+W t x+W t y := by
  by_cases h : x ≤ 2*t ∧ y ≤ 2*t
  · linarith only [w_close ht h.1,w_close ht h.2,sq_nonneg (x+y-2*t),
      show D t = 3*t^2-2*t^3 from rfl]
  by_cases hl : t ≤ x ∧ t ≤ y
  · rw [D]
    linarith only [w_tangent ht hl.1,w_tangent ht hl.2,
      mul_nonneg (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hl.2)]
  have hn := ht.1
  by_cases he : x ≤ t
  · exact pair_far ht hx hy he (by by_contra! h'; exact h ⟨by linarith,h'.le⟩)
  have he' : y ≤ t := by by_contra! h'; exact hl ⟨le_of_not_ge he,h'.le⟩
  have hr : 2*t ≤ x := by by_contra! h'; exact h ⟨h'.le,by linarith⟩
  linarith only [pair_far ht hy hx he' hr]

end Belief.Polar
