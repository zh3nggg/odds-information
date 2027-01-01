import Odds.Variance.Upper
import Odds.FiniteLaw

/-! A finite table lists a truth value and a row of three posteriors. Random
cyclic shifts convert aggregate calibration into the three separate identities. -/
noncomputable section
namespace Belief.Polar
open Finset MeasureTheory
open scoped MeasureTheory

structure Table (α : Type) [Fintype α] (p V : ℝ) where
  w : α → ℝ
  b : α → ℝ
  r : α → Vec
  lower : ∀ s, 0 ≤ w s
  total : ∑ s, w s = 1
  binary : ∀ s, b s=0 ∨ b s=1
  prior : ∑ s, w s*b s = p
  test : ∀ g : ℝ → ℝ, ∑ s, w s * wages g (b s) (r s) = 0
  profit : ∑ s, w s*score (r s) = V

variable {α : Type} [Fintype α] {p V : ℝ}

def complement (L : Table α (1-p) V) : Table α p V where
  w := L.w
  b := fun s => 1-L.b s
  r := fun s => flip (L.r s)
  lower := L.lower
  total := L.total
  binary s := by rcases L.binary s with h|h <;> simp [h]
  prior := by simp only [mul_sub,mul_one,sum_sub_distrib,L.total,L.prior]; ring
  test g := by simp only [wages_flip]; exact L.test _
  profit := by simp only [score_flip]; exact L.profit

def shift (r : Vec) (j : Agent) : Vec := fun i => r (j+i)

lemma score_shift (r : Vec) (j : Agent) : score (shift r j) = score r := by
  have ha : avg (shift r j) = avg r := by
    unfold avg
    rw [← Equiv.sum_comp (Equiv.addLeft j) r]
    rfl
  unfold score
  rw [ha]
  have hs := Equiv.sum_comp (Equiv.addLeft j) (fun i => (r i-avg r)^2)
  exact congrArg (fun x : ℝ => x/3) hs

variable (L : Table α p V)

def mass (a : α × Agent) : ℝ := L.w a.1/3
def label (a : α × Agent) : ℝ := L.b a.1
def report (a : α × Agent) := shift (L.r a.1) a.2

lemma mass_nn (a : α × Agent) : 0 ≤ mass L a := div_nonneg (L.lower _) (by norm_num)

lemma average_row (f : α → ℝ) :
    ∑ a, mass L a * f a.1 = ∑ s, L.w s * f s := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp [mass,Agent]
  ring

lemma mass_total : ∑ a, mass L a = 1 := by
  simpa only [mul_one,L.total] using average_row L (fun _ => 1)

lemma exact_test (i : Agent) (g : ℝ → ℝ) :
    ∑ a, mass L a * (g (report L a i)*(report L a i-label L a)) = 0 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s, 1/3*(L.w s*wages g (L.b s) (L.r s)) := by
      apply sum_congr rfl
      intro s _
      have e := Equiv.sum_comp (Equiv.addRight i)
        (fun j => g (L.r s j)*(L.r s j-L.b s))
      change ∑ j : Agent, L.w s/3 * (g (L.r s (j+i))*(L.r s (j+i)-L.b s)) = _
      rw [← mul_sum]
      change L.w s/3 * (∑ j, g (L.r s ((Equiv.addRight i) j))*
        (L.r s ((Equiv.addRight i) j)-L.b s)) = _
      rw [e,wages]
      ring
    _ = 0 := by rw [← mul_sum,L.test,mul_zero]

local instance worldMeas : MeasurableSpace (α × Agent) := ⊤
local instance worldSingleton : MeasurableSingletonClass (α × Agent) := ⟨fun _ => trivial⟩

abbrev signal (i : Agent) := MeasurableSpace.comap (fun a => report L a i) inferInstance

lemma signal_le (i : Agent) : signal L i ≤ (inferInstance : MeasurableSpace (α × Agent)) :=
  (measurable_of_finite (fun a => report L a i)).comap_le

include L in
theorem realised : V ∈ possible p := by
  let μ : Measure (α × Agent) := atomicLaw (mass L)
  let E := (label L) ⁻¹' ({1} : Set ℝ)
  have hm : MeasurableSet E := trivial
  have hb : bit E = label L := by
    funext a
    have hu : label L a=0 ∨ label L a=1 := L.binary _
    rcases hu with he|he <;> simp [bit,E,he,Set.indicator]
  have hh : ∀ᵐ a ∂μ, report L a = posterior μ (label L) (signal L) a := by
    have hu : ∀ᵐ a ∂μ, ∀ i, report L a i = μ[label L|signal L i] a := by
      apply Filter.eventually_all.mpr
      intro i
      exact posterior_of_test (a := label L) (r := fun a => report L a i)
        (mass_nn L) (mass_total L) (exact_test L i)
    filter_upwards [hu] with a ha
    exact funext ha
  refine ⟨α × Agent,inferInstance,μ,E,signal L,law_prob (mass_nn L) (mass_total L),hm,?_,
    signal_le L,?_⟩
  · rw [← bit_mean hm,hb,law_integral (mass_nn L) (mass_total L)]
    exact (average_row L L.b).trans L.prior
  rw [hb]
  calc
    _ = ∫ a, score (report L a) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh] with a ha
      exact congrArg score ha.symm
    _ = _ := by
      rw [law_integral (mass_nn L) (mass_total L)]
      simp only [report,score_shift]
      exact (average_row L (fun s => score (L.r s))).trans L.profit

end Belief.Polar
