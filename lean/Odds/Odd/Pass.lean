import Odds.Odd.Grid

/-! Any measurable report constraint valid in one state propagates across
calibrated signals to the other state, with a possible endpoint exception. -/
noncomputable section
namespace Belief.Odd
open MeasureTheory
open scoped MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {b : Ω → ℝ} {r : Ω → ι → ℝ}

structure Calibrated (μ : Measure Ω) (b : Ω → ℝ) (r : Ω → ι → ℝ) : Prop where
  range : ∀ᵐ ω ∂μ, ∀ i, UnitInterval (r ω i)
  bit : ∀ᵐ ω ∂μ, b ω=0 ∨ b ω=1
  tested : ∀ (i : ι) (g : ℝ → ℝ) (C : ℝ), Measurable g → (∀ x, UnitInterval x → ‖g x‖ ≤ C) →
    Integrable (fun ω => g (r ω i)*(r ω i-b ω)) μ ∧
    (∫ ω, g (r ω i)*(r ω i-b ω) ∂μ)=0

lemma spread (hc : Calibrated μ b r) (i : ι) {a : ℝ} (ha : a=0 ∨ a=1)
    {S : Set ℝ} (hS : MeasurableSet S) (hknown : ∀ᵐ ω ∂μ, b ω≠a → r ω i ∈ S) :
    ∀ᵐ ω ∂μ, r ω i=a ∨ r ω i ∈ S := by
  let g := Sᶜ.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hS.compl
  have hb (x : ℝ) (_ : UnitInterval x) : ‖g x‖ ≤ 1 := by
    by_cases h : x ∈ S <;> simp [g,h]
  let F := fun ω => g (r ω i)*(r ω i-b ω)
  obtain ⟨hi,he⟩ : Integrable F μ ∧ (∫ ω, F ω ∂μ)=0 := hc.tested i g 1 hg hb
  have hzero : F =ᵐ[μ] (fun _ => 0) := by
    rcases ha with rfl|rfl
    · have hnn : (fun _ => (0:ℝ)) ≤ᵐ[μ] F := by
        filter_upwards [hknown,hc.range] with ω hw hr
        by_cases h : r ω i ∈ S
        · simp [F,g,h]
        have e : b ω=0 := by by_contra he'; exact h (hw he')
        simpa [F,g,h,e] using (hr i).1
      exact ((integral_eq_iff_of_ae_le (integrable_const _) hi hnn).mp (by simp [he])).symm
    have hnp : F ≤ᵐ[μ] (fun _ => (0:ℝ)) := by
      filter_upwards [hknown,hc.range] with ω hw hr
      by_cases h : r ω i ∈ S
      · simp [F,g,h]
      have e : b ω=1 := by by_contra he'; exact h (hw he')
      simpa [F,g,h,e] using (hr i).2
    exact (integral_eq_iff_of_ae_le hi (integrable_const _) hnp).mp (by simp [he])
  filter_upwards [hknown,hzero] with ω hw hz
  by_cases h : r ω i ∈ S
  · exact Or.inr h
  have e : b ω=a := by by_contra he'; exact h (hw he')
  left
  simpa [F,g,h,e,sub_eq_zero] using hz

end Belief.Odd
