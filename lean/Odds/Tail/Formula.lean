import Odds.Tail.Price

/-! Contact value for the small prior branch. -/
noncomputable section
namespace Belief.Tail

def parameter (m p : ℝ) : ℝ := (m+1)*p/(1+m*p)
def scaled (m p t : ℝ) : ℝ := (1-p)*2*m*t^2+p*m*(m+1)*(1-t)^2
def value (m p : ℝ) : ℝ := scaled m p (parameter m p)/(2*m+1)^2

variable {m p t : ℝ}

lemma parameter_ok (hm : 2 ≤ m) (hp : 0 ≤ p) (hu : m*(2*m+1)*p ≤ 1) :
    Good m (parameter m p) := by
  have hn : 0 ≤ m := by linarith
  have hd : 0 < 1+m*p := by positivity
  unfold parameter
  refine ⟨hm,by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [hu]

lemma balance (hm : 0 ≤ m) (hp : 0 ≤ p) :
    (1-p)*parameter m p=p*(m+1)*(1-parameter m p) := by
  have hd : 0 < 1+m*p := by positivity
  unfold parameter
  field_simp
  ring

lemma parameter_mem (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : p ≤ 1) :
    UnitInterval (parameter m p) := by
  unfold parameter
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith only [hu])⟩

lemma contact (hm : 0 ≤ m) (hp : 0 ≤ p) :
    offContact m (parameter m p)+(onContact m (parameter m p)-offContact m (parameter m p))*p =
      scaled m p (parameter m p) := by
  unfold offContact onContact scaled
  linarith only [congrArg (fun z : ℝ => m*parameter m p*(1-parameter m p)*z) (balance hm hp)]

theorem gap (hm : 0 ≤ m) (hp : 0 ≤ p) :
    p*(1-p)/4-value m p =
      p*(1-p)*(1-m*(2*m+1)*p)^2/(4*(2*m+1)^2*(1+m*p)^2) := by
  unfold value scaled parameter
  have h₀ : 0 < 1+m*p := by positivity
  have h₁ : 0 < 2*m+1 := by positivity
  field_simp
  ring

end Belief.Tail
