import Odds.Tail.Price

/-! On a false row, first clip at t, then compare the sum of residual
squares against the off-diagonal products. -/
noncomputable section
namespace Belief.Tail
open Finset

variable {ι : Type*} [Fintype ι] {r s : ι → ℝ} {m t : ℝ}

def total (r : ι → ℝ) : ℝ := ∑ i, r i
def cross (r : ι → ℝ) : ℝ := (total r)^2-∑ i, (r i)^2
def residual (t : ℝ) (r : ι → ℝ) : ℝ := ∑ i, r i*(t-r i)^2

lemma cross_eq (r : ι → ℝ) : cross r = ∑ i, r i*(total r-r i) := by
  simp only [cross,sq,mul_sub,sum_sub_distrib,← sum_mul]
  rfl

lemma item_le (hr : ∀ i, 0 ≤ r i) (j : ι) : r j ≤ total r :=
  single_le_sum (f := r) (fun i _ => hr i) (mem_univ j)

lemma cross_nn (hr : ∀ i, 0 ≤ r i) : 0 ≤ cross r := by
  rw [cross_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hr i) (sub_nonneg.mpr (item_le hr i))

lemma cross_mono (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i ≤ s i) : cross r ≤ cross s := by
  classical
  rw [cross_eq,cross_eq]
  apply sum_le_sum
  intro i _
  apply mul_le_mul (hs i) _ (sub_nonneg.mpr (item_le hr i)) ((hr i).trans (hs i))
  unfold total
  rw [← sum_erase_eq_sub (mem_univ i),← sum_erase_eq_sub (mem_univ i)]
  exact sum_le_sum fun j _ => hs j

lemma residual_big (hr : ∀ i, 0 ≤ r i) (hl : ∀ i, r i ≤ t)
    (ht : 0 ≤ t) (ha : t ≤ total r) : residual t r ≤ t*cross r := by
  rw [cross_eq,mul_sum]
  apply sum_le_sum
  intro i _
  have he : (t-r i)*(t-r i) ≤ t*(total r-r i) :=
    mul_le_mul (by linarith only [hr i]) (by linarith only [ha]) (sub_nonneg.mpr (hl i)) ht
  linarith only [mul_le_mul_of_nonneg_left he (hr i)]

lemma residual_small (hr : ∀ i, 0 ≤ r i) (t : ℝ) :
    residual t r ≤ total r*(t-total r)^2+2*t*cross r := by
  have he : total r*(t-total r)^2 = ∑ i, r i*(t-total r)^2 := by rw [← sum_mul]; rfl
  rw [he,cross_eq,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht := (hr i).trans (item_le hr i)
  have hc := mul_nonneg (sub_nonneg.mpr (item_le hr i)) (add_nonneg ht (hr i))
  linarith only [mul_nonneg (hr i) hc]

lemma clipped (h : Good m t) (hr : ∀ i, 0 ≤ r i) (hl : ∀ i, r i ≤ t) :
    2*(∑ i, P m t (r i)) ≤ offContact m t+cross r := by
  have hm := many_nn h
  have ht := h.lower
  have hc := sub_nonneg.mpr h.upper
  have he : (∑ i, P m t (r i)) =
      2*m*t^2*total r-m*t*(∑ i, (r i)^2)+(1-2*m*t)*residual t r := by
    unfold residual total
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [P,f_low (hl i)]
    ring
  have hbase : offContact m t+cross r-2*(∑ i, P m t (r i)) =
      2*m*t*(total r-t)^2+(1-2*m*t)*(cross r-2*residual t r) := by
    rw [he]
    unfold cross offContact
    ring
  rcases le_total t (total r) with ha|ha
  · have hh : 2*residual t r ≤ cross r := by
      linarith only [residual_big hr hl ht ha,
        mul_le_mul_of_nonneg_right (quarter h) (cross_nn hr),cross_nn hr]
    linarith only [hbase,mul_nonneg hc (sub_nonneg.mpr hh),
      mul_nonneg (mul_nonneg hm ht) (sq_nonneg (total r-t))]
  have hh : 2*residual t r ≤ 2*total r*(t-total r)^2+cross r := by
    linarith only [residual_small hr t,mul_le_mul_of_nonneg_right (quarter h) (cross_nn hr)]
  have he' : (1-2*m*t)*total r ≤ m*t := by
    linarith only [mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_right h.many ht,
      mul_nonneg hm (sq_nonneg t),ht]
  linarith only [hbase,mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_right he' (sq_nonneg (total r-t))]

theorem false_side (h : Good m t) (hr : ∀ i, 0 ≤ r i) :
    2*(∑ i, P m t (r i)) ≤ offContact m t+cross r := by
  let s := fun i => min (r i) t
  have hn : ∀ i, 0 ≤ s i := fun i => le_min (hr i) h.lower
  have he := clipped h hn (fun i => min_le_right _ _)
  have he' : (∑ i, P m t (s i)) = ∑ i, P m t (r i) :=
    sum_congr rfl fun i _ => clip h _
  rw [he'] at he
  exact he.trans (add_le_add_right (cross_mono hn (fun i => min_le_left _ _)) _)

end Belief.Tail
