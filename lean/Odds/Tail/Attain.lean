import Odds.Tail.Daisy
import Odds.Odd.Boundary

/-! Realization of the daisy values on a finite sample space. -/
noncomputable section
namespace Belief.Tail
open Finset MeasureTheory
open scoped MeasureTheory

variable {k : ℕ} {p t : ℝ}

lemma scaled_expectation (e : Fin (2*k+1) ≃ Agents k) (p t : ℝ) :
    (2*(k:ℝ)+1)^2*(∑ s, weight k p s*Odd.variance (fun i => row t s (e i)))=scaled k p t := by
  rw [mul_sum]
  have he (s : World k) : (2*(k:ℝ)+1)^2*
      (weight k p s*Odd.variance (fun i => row t s (e i))) =
      weight k p s*(if s=none then (k:ℝ)*(k+1)*(1-t)^2 else 2*k*t^2) := by
    rw [mul_left_comm,scaled_row]
  simp_rw [he]
  rw [Fintype.sum_option]
  simp [weight,scaled,nsmul_eq_mul]
  field_simp
  ring

local instance sampleMeas : MeasurableSpace (World k) := ⊤
local instance sampleSingleton : MeasurableSingletonClass (World k) := ⟨fun _ => trivial⟩

abbrev signal (k : ℕ) (t : ℝ) (i : Agents k) :=
  MeasurableSpace.comap (fun s : World k => row t s i) inferInstance

lemma signal_le (k : ℕ) (t : ℝ) (i : Agents k) :
    signal k t i ≤ (inferInstance : MeasurableSpace (World k)) :=
  (measurable_of_finite (fun s : World k => row t s i)).comap_le

theorem attained (k : ℕ) (hp : UnitInterval p) : value k p ∈ Odd.possible (2*k+1) p := by
  let e := Fintype.equivOfCardEq (α := Fin (2*k+1)) (β := Agents k)
      ((Fintype.card_fin _).trans (card_agents k).symm)
  let μ : Measure (World k) := atomicLaw (weight k p)
  let E := ({none} : Set (World k))
  let t := parameter k p
  let info := fun i => signal k t (e i)
  have hm : MeasurableSet E := trivial
  have hb : Odd.bit E=truth := by
    funext s
    by_cases h : s=none <;> simp [Odd.bit,E,truth,h]
  have hw : ∀ s, 0 ≤ weight k p s := weight_nn hp
  have ht := weight_total k p
  have hh : ∀ᵐ s ∂μ, (fun i => row t s (e i))=Odd.reports μ truth info s := by
    have hu : ∀ᵐ s ∂μ, ∀ i, row t s (e i)=μ[truth|info i] s := by
      apply Filter.eventually_all.mpr
      intro i
      exact posterior_of_test (a := truth) (r := fun s => row t s (e i)) hw ht (test hp.1 _)
    filter_upwards [hu] with s h
    exact funext h
  refine ⟨World k,inferInstance,μ,E,info,law_prob hw ht,hm,?_,fun i => signal_le _ _ _,?_⟩
  · rw [← Odd.bit_mean hm,hb,law_integral hw ht,prior]
  rw [hb]
  calc
    _ = ∫ s, Odd.variance (fun i => row t s (e i)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hh] with s h
      exact congrArg Odd.variance h.symm
    _ = _ := by
      rw [law_integral hw ht,value,eq_div_iff (by positivity),mul_comm]
      exact scaled_expectation e p t

end Belief.Tail
