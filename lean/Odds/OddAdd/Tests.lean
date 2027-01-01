import Odds.Odd.Boundary
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Continuous tests suffice to identify a forecast with the conditional
expectation given that forecast.  Compare the two weighted laws of the
forecast and then test both laws on Borel sets.
-/
noncomputable section
namespace Belief.Odd
open MeasureTheory
open scoped MeasureTheory ENNReal BoundedContinuousFunction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {x b : Ω → ℝ}

private def weighted (μ : Measure Ω) (x f : Ω → ℝ) :=
  (μ.withDensity fun ω => ENNReal.ofReal (f ω)).map x

omit [IsProbabilityMeasure μ] in
private lemma weighted_formula (hx : Measurable x) {f : Ω → ℝ}
    (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω) {z : ℝ → ℝ} (hz : Measurable z) :
    (∫ y, z y ∂weighted μ x f) = ∫ ω, z (x ω) * f ω ∂μ := by
  rw [weighted, integral_map hx.aemeasurable hz.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm (f _)]

omit [IsProbabilityMeasure μ] in
private lemma weighted_finite {f : Ω → ℝ} (hf : Integrable f μ) :
    IsFiniteMeasure (weighted μ x f) := by
  let _ := isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
  unfold weighted
  infer_instance

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

/-- A probability law supported on continuous nonnegative reports and outcomes
is calibrated once all continuous tests of each report have zero price. -/
theorem conditional_of_continuous_tests
    (hx : Continuous x) (hb : Continuous b) (hxn : ∀ ω, 0 ≤ x ω) (hbn : ∀ ω, 0 ≤ b ω)
    (ht : ∀ g : ℝ → ℝ, Continuous g → (∫ ω, g (x ω)*(x ω-b ω) ∂μ)=0) :
    x =ᵐ[μ] μ[b|MeasurableSpace.comap x inferInstance] := by
  have xi : Integrable x μ := hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bi : Integrable b μ := hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let _ := weighted_finite (x := x) xi
  let _ := weighted_finite (x := x) bi
  have he : weighted μ x x=weighted μ x b := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have hg : Continuous fun ω => g (x ω) := g.continuous.comp hx
    rw [weighted_formula hx.measurable hx.measurable hxn g.continuous.measurable,
        weighted_formula hx.measurable hb.measurable hbn g.continuous.measurable,
        ← sub_eq_zero, ← integral_sub (μ := μ)
          (f := fun ω => g (x ω)*x ω) (g := fun ω => g (x ω)*b ω)
          ((hg.mul hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hg.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [← mul_sub]
    exact ht _ g.continuous
  have hm : MeasurableSpace.comap x inferInstance ≤ mΩ := hx.measurable.comap_le
  have hxm : Measurable[MeasurableSpace.comap x inferInstance] x :=
    measurable_iff_comap_le.mpr le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq hm bi (fun _ _ _ => xi.integrableOn)
    ?_ hxm.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨u,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let g := u.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hu
  have ht' : (∫ z, g z ∂weighted μ x x)=(∫ z, g z ∂weighted μ x b) := by rw [he]
  rw [weighted_formula hx.measurable hx.measurable hxn hg,
    weighted_formula hx.measurable hb.measurable hbn hg] at ht'
  have hind (f : Ω → ℝ) :
      (fun ω => g (x ω)*f ω)=(x ⁻¹' u).indicator f := by
    funext ω
    by_cases hw : x ω ∈ u <;> simp [g, Set.indicator,hw]
  rw [hind, hind, integral_indicator (hm _ hs), integral_indicator (hm _ hs)] at ht'
  exact ht'

#print axioms conditional_of_continuous_tests
end Belief.Odd
