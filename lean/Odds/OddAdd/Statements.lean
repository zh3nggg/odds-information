import Odds.OddAdd.Compact
import Odds.Tail.Sharp
import Odds.Variance.Sharp

/-! Common definitions and statements for all odd panel sizes. -/
noncomputable section
namespace Belief.Odd
open MeasureTheory
open scoped MeasureTheory

variable {p : ℝ}

lemma triple_variance (r : Fin 3 → ℝ) : variance r=Polar.score r := by
  simp [variance,mean,Polar.score,Polar.avg]

lemma triple_possible (p : ℝ) : possible 3 p=Polar.possible p := by
  simp only [possible,Polar.possible,objective,Polar.objective,triple_variance]
  rfl

theorem triple_maximum (hp : UnitInterval p) :
    IsGreatest (possible 3 p)
      (let q := min p (1-p)
       if q ≤ 1/3 then 2*q*(1-(2*q/(1+q))^2)/9 else p*(1-p)/4) := by
  rw [triple_possible]
  have h := Polar.sharp (p := p) hp
  dsimp only
  suffices Polar.value p =
      (if min p (1-p) ≤ 1/3 then 2*min p (1-p)*(1-(2*min p (1-p)/(1+min p (1-p)))^2)/9
        else p*(1-p)/4) by rwa [← this]
  unfold Polar.value
  rcases le_total p (1-p) with h'|h'
  · rw [min_eq_left h',ite_eq_left (show p ≤ 2/3 by linarith)]
    rfl
  rw [min_eq_right h',ite_eq_right (show ¬ p ≤ 1/3 by linarith)]
  rcases lt_trichotomy p (2/3) with hl|he|hg
  · rw [ite_eq_left hl.le, ite_eq_right (by linarith : ¬ 1-p ≤ 1/3)]
  · rw [he]; norm_num
  rw [ite_eq_right hg.not_ge, ite_eq_left (by linarith : 1-p ≤ 1/3)]
  rfl

theorem triple_classification (hp : UnitInterval p) :
    sSup (possible 3 p)=p*(1-p)/4 ↔ min p (1-p)=0 ∨ 1/3 ≤ min p (1-p) := by
  rw [triple_possible, (Polar.sharp (p := p) hp).csSup_eq]
  rcases hp.1.eq_or_lt with he|hl
  · rw [← he]; norm_num [Polar.value,Polar.tail]
  rcases hp.2.eq_or_lt with he|hu
  · rw [he]; norm_num [Polar.value,Polar.tail]
  rw [Polar.sharp_range hl hu]
  have h0 : 0 < min p (1-p) := lt_min hl (sub_pos.mpr hu)
  simp only [Set.mem_Icc,le_min_iff,h0.ne',false_or]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨hl,by linarith⟩
  rintro ⟨he,hf⟩
  exact ⟨he,by linarith⟩

#print axioms triple_maximum
#print axioms triple_classification
end Belief.Odd
