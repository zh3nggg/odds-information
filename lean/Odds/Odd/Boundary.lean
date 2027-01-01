import Odds.Odd.Realize
import Odds.Odd.Continuous

/-!
For every odd n = 2m+1 ≥ 5, classify exactly the priors permitting
equality in the universal variance bound. Each attainable prior, including
irrational ones, has a finite witness. This theorem concerns attainment,
without assigning the smaller optimal value at the other priors.
-/
noncomputable section
namespace Belief.Odd
open MeasureTheory

def possible (n : ℕ) (p : ℝ) : Set ℝ :=
  {z | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
    (E : Set Ω) (info : Fin n → MeasurableSpace Ω), IsProbabilityMeasure μ ∧
    MeasurableSet E ∧ μ.real E=p ∧ (∀ i, info i ≤ mΩ) ∧ objective μ (bit E) info=z}

variable {m n : ℕ} {p : ℝ}

lemma finite_possible (h : FiniteAttains n p) : p*(1-p)/4 ∈ possible n p := by
  obtain ⟨Ω,_,mΩ,μ,E,info,hμ,hE,hp,hf,he⟩ := h
  exact ⟨Ω,mΩ,μ,E,info,hμ,hE,hp,hf,he⟩

lemma universal (hn : 0 < n) {z : ℝ} (hz : z ∈ possible n p) : z ≤ p*(1-p)/4 := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Ω,mΩ,μ,E,info,hμ,hE,rfl,hf,rfl⟩ := hz
  have ha : Integrable (bit E) μ := (integrable_const _).indicator hE
  have hb : ∀ᵐ ω ∂μ, bit E ω=0 ∨ bit E ω=1 := Filter.Eventually.of_forall (bit_values E)
  exact (upper_iff hf ha hb (bit_mean hE)).1

theorem finite_witness (hn : n=2*m+1) (hm : 2 ≤ m)
    (he : eligible m (min p (1-p))) : FiniteAttains n p := by
  subst n
  exact realised (by omega) (sufficient hm he)

theorem attainment_iff (hn : n=2*m+1) (hm : 2 ≤ m) :
    p*(1-p)/4 ∈ possible n p ↔ eligible m (min p (1-p)) := by
  refine ⟨?_,fun h => finite_possible (finite_witness hn hm h)⟩
  rintro ⟨Ω,mΩ,μ,E,info,hμ,hE,rfl,hf,he⟩
  exact necessary ((Fintype.card_fin n).trans hn) hm hE hf he

theorem finite_iff (hn : n=2*m+1) (hm : 2 ≤ m) :
    FiniteAttains n p ↔ p*(1-p)/4 ∈ possible n p :=
  ⟨finite_possible,fun h => finite_witness hn hm ((attainment_iff hn hm).mp h)⟩

theorem greatest_iff (hn : n=2*m+1) (hm : 2 ≤ m) :
    IsGreatest (possible n p) (p*(1-p)/4) ↔ eligible m (min p (1-p)) := by
  rw [← attainment_iff hn hm]
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ hz => universal (by omega) hz⟩⟩

theorem classification (hn : n=2*m+1) (hm : 2 ≤ m) (p : ℝ) :
    IsGreatest (possible n p) (p*(1-p)/4) ↔
      min p (1-p)=0 ∨ 1/((n:ℝ)*((m:ℝ)-1)) ≤ min p (1-p) ∨
      ∃ k : ℕ, 0 < k ∧ min p (1-p)=(k:ℝ)/((n:ℝ)*(((m:ℝ)-1)*k+1)) := by
  rw [greatest_iff hn hm,hn,count_cast]
  rfl

theorem five (p : ℝ) :
    IsGreatest (possible 5 p) (p*(1-p)/4) ↔
      min p (1-p)=0 ∨ 1/5 ≤ min p (1-p) ∨
      ∃ k : ℕ, 0 < k ∧ min p (1-p)=(k:ℝ)/(5*((k:ℝ)+1)) := by
  have h := classification (n := 5) (m := 2) rfl (by decide) p
  norm_num at h ⊢
  exact h

#print axioms classification
#print axioms finite_iff
#print axioms five
end Belief.Odd
