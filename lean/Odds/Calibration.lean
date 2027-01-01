import Odds.Width
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A calibrated bet has zero expected value for arbitrary information. -/
noncomputable section
namespace Belief
open Finset MeasureTheory
open scoped MeasureTheory

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {a : Ω → ℝ}

section Calibration
variable {m : MeasurableSpace Ω}

theorem posterior_range (hm : m ≤ mΩ) (ha : Integrable a μ)
    (hb : ∀ᵐ ω ∂μ, a ω = 0 ∨ a ω = 1) :
    ∀ᵐ ω ∂μ, μ[a|m] ω ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ : (0 : Ω → ℝ) ≤ᵐ[μ] a := by
    filter_upwards [hb] with ω hw
    change 0 ≤ a ω
    rcases hw with he | he <;> simp [he]
  have h₁ : a ≤ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [hb] with ω hw
    rcases hw with he | he <;> simp [he]
  have h₂ := condExp_mono (m := m) ha (integrable_const _) h₁
  rw [condExp_const hm] at h₂
  filter_upwards [condExp_nonneg (m := m) h₀, h₂] with ω hlo hup
  exact ⟨hlo, hup⟩

/-- A bounded measurable bet against a posterior's own forecast error has mean zero. -/
theorem payoff_bounded (hm : m ≤ mΩ) (ha : Integrable a μ)
    (hb : ∀ᵐ ω ∂μ, a ω = 0 ∨ a ω = 1) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g t‖ ≤ C) :
    Integrable (fun ω => g (μ[a|m] ω) * (μ[a|m] ω - a ω)) μ ∧
    (∫ ω, g (μ[a|m] ω) * (μ[a|m] ω - a ω) ∂μ) = 0 := by
  let f : Ω → ℝ := fun ω => g (μ[a|m] ω)
  have hf : StronglyMeasurable[m] f :=
    (hg.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have hf' := (hf.mono hm).aestronglyMeasurable (μ := μ)
  have hbound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C := by
    filter_upwards [posterior_range (mΩ := mΩ) (μ := μ) hm ha hb] with ω hw
    exact hC _ hw
  have h₁ : Integrable (f * μ[a|m]) μ := integrable_condExp.bdd_mul hf' hbound
  have h₂ : Integrable (f * a) μ := ha.bdd_mul hf' hbound
  change Integrable (f * (μ[a|m] - a)) μ ∧ (∫ ω, (f * (μ[a|m] - a)) ω ∂μ) = 0
  rw [mul_sub]
  refine ⟨h₁.sub h₂, ?_⟩
  simp only [Pi.sub_apply, integral_sub h₁ h₂, sub_eq_zero]
  calc
    _ = ∫ ω, μ[f * a|m] ω ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf h₂ ha).symm
    _ = _ := integral_condExp hm

/-- A continuous bet against a posterior's own forecast error has mean zero. -/
theorem calibrated_payoff (hm : m ≤ mΩ) (ha : Integrable a μ)
    (hb : ∀ᵐ ω ∂μ, a ω = 0 ∨ a ω = 1) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun ω => g (μ[a|m] ω) * (μ[a|m] ω - a ω)) μ ∧
    (∫ ω, g (μ[a|m] ω) * (μ[a|m] ω - a ω) ∂μ) = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  exact payoff_bounded (mΩ := mΩ) (μ := μ) (m := m) hm ha hb hg.measurable hC

end Calibration

variable [Fintype ι] [Nonempty ι]

theorem width_measurable {r : ι → Ω → ℝ} (hr : ∀ i, Measurable (r i)) :
    Measurable (fun ω => width (fun i => r i ω)) := by
  have hup := Finset.measurable_sup' (s := univ) (f := r) univ_nonempty (fun i _ => hr i)
  have hlo : Measurable (univ.inf' univ_nonempty r) :=
    Finset.inf'_induction univ_nonempty _ (fun _ hf _ hg => hf.inf hg) (fun i _ => hr i)
  have hu : Measurable (fun ω => univ.sup' univ_nonempty r ω - univ.inf' univ_nonempty r ω) :=
    hup.sub hlo
  simpa only [width, Finset.sup'_apply, Finset.inf'_apply] using hu

end Belief
