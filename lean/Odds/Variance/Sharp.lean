import Odds.Variance.Witness

/-!
For any fixed prior the largest expected population variance of three
Bayesian posteriors is attained. The standard variance bound is sharp
at the middle priors and strictly loose near the nondegenerate endpoints.
-/
noncomputable section
namespace Belief.Polar
open MeasureTheory

theorem sharp {p : ℝ} (hp : InUnit p) : IsGreatest (possible p) (value p) := by
  refine ⟨attained hp,?_⟩
  rintro z ⟨Ω,mΩ,μ,E,info,hμ,hE,rfl,hf,rfl⟩
  exact upper hE hf

theorem maximum {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (possible p)
      (if p ≤ 1/3 then 2*p*(1-(2*p/(1+p))^2)/9 else
       if p ≤ 2/3 then p*(1-p)/4 else
       2*(1-p)*(1-(2*(1-p)/(1+(1-p)))^2)/9) := sharp hp

theorem half_maximum : IsGreatest (possible (1/2)) (1/16) := by
  simpa only [show value (1/2)=1/16 by norm_num [value]] using
    sharp (p := 1/2) (by norm_num [InUnit])

lemma tail_gap {p : ℝ} (hp : 0 ≤ p) :
    p*(1-p)/4-tail p = p*(1-p)*(1-3*p)^2/(36*(1+p)^2) := by
  have hn : 0 < 1+p := by linarith
  unfold tail param
  field_simp
  ring

lemma tail_strict {p : ℝ} (hp : 0 < p) (hu : p < 1/3) : tail p < p*(1-p)/4 := by
  have ha : 0 < 1-p := by linarith
  have hb : 0 < 1-3*p := by linarith
  apply sub_pos.mp
  rw [tail_gap hp.le]
  positivity

theorem sharp_range {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    value p = p*(1-p)/4 ↔ p ∈ Set.Icc (1/3:ℝ) (2/3) := by
  unfold value
  split_ifs with h h'
  · rcases h.lt_or_eq with hl|rfl
    · exact iff_of_false (tail_strict hp hl).ne (fun he => hl.not_ge he.1)
    norm_num [tail,param]
  · exact iff_of_true rfl ⟨le_of_not_ge h,h'⟩
  refine iff_of_false ?_ (fun he => h' he.2)
  have he := tail_strict (p := 1-p) (by linarith) (by linarith)
  exact ne_of_lt (by linarith only [he])

#print axioms maximum
#print axioms half_maximum
#print axioms sharp_range
end Belief.Polar
