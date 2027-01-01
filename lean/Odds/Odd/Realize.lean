import Odds.Odd.Family

/-! Any balanced finite family gives actual event posteriors after
uniformly shifting the rows. The probability space is finite. -/
noncomputable section
namespace Belief.Odd
open Finset MeasureTheory
open scoped MeasureTheory

variable {n : ℕ} {u p : ℝ} {α : Type}

def entry (l : List ℝ) (hl : l.length=n) (i : Fin n) : ℝ := l.get (Fin.cast hl.symm i)

lemma entry_total (l : List ℝ) (hl : l.length=n) (g : Test) :
    (∑ i, g (entry l hl i))=(l.map g).sum := by
  subst n
  simp [entry,← Fin.sum_ofFn]

def FiniteAttains (n : ℕ) (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
    (E : Set Ω) (info : Fin n → MeasurableSpace Ω),
    IsProbabilityMeasure μ ∧ MeasurableSet E ∧ μ.real E=p ∧ (∀ i, info i ≤ mΩ) ∧
    objective μ (bit E) info=p*(1-p)/4

variable [Fintype α] [NeZero n] {w b : α → ℝ} {l : α → List ℝ}

def mass (n : ℕ) (w : α → ℝ) (a : α × Fin n) : ℝ :=
  (w a.1/∑ s, w s)/n

omit [NeZero n] in
lemma mass_nn (hn : ∀ s, 0 ≤ w s) (a : α × Fin n) : 0 ≤ mass n w a :=
  div_nonneg (div_nonneg (hn _) (sum_nonneg fun s _ => hn s)) (by positivity)

lemma average_row (w f : α → ℝ) :
    (∑ a, mass n w a*f a.1)=(∑ s, w s*f s)/(∑ s, w s) := by
  rw [Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro s _
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  simp only [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne']
  ring

lemma mass_total (hp : 0 < ∑ s, w s) : ∑ a, mass n w a=1 := by
  simpa only [mul_one,div_self hp.ne'] using average_row (n := n) w (fun _ => 1)

variable (hr : ∀ s, Ready n u (b s) (l s))

def report (a : α × Fin n) (i : Fin n) : ℝ :=
  entry (l a.1) (hr a.1).2.1 (a.2+i)

omit [Fintype α] in
lemma report_sum (a : α × Fin n) :
    ∑ i, report hr a i=u+n*b a.1/2 := by
  have hh := Equiv.sum_comp (Equiv.addLeft a.2) (entry (l a.1) (hr a.1).2.1)
  have he := entry_total (l a.1) (hr a.1).2.1 id
  simp only [id_eq,List.map_id] at he
  exact hh.trans (he.trans (hr a.1).2.2)

lemma rotated_test (ht : ∀ g, (∑ i, w i*bill (b i) (l i) g)=0)
    (i : Fin n) (g : Test) :
    ∑ a, mass n w a*(g (report hr a i)*(report hr a i-b a.1))=0 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s, (w s*bill (b s) (l s) g)/(∑ t, w t)/n := by
      apply sum_congr rfl
      intro s _
      let h := fun x => term (b s) x g
      let f := entry (l s) (hr s).2.1
      have he : (∑ j, h (f (j+i)))=bill (b s) (l s) g :=
        (Equiv.sum_comp (Equiv.addRight i) (fun j => h (f j))).trans (entry_total _ _ h)
      change (∑ j, (w s/(∑ t, w t))/n * h (f (j+i)))=_
      rw [← mul_sum,he]
      ring
    _ = 0 := by rw [← sum_div,← sum_div,ht,zero_div,zero_div]

local instance worldMeas : MeasurableSpace (α × Fin n) := ⊤
local instance worldSingleton : MeasurableSingletonClass (α × Fin n) := ⟨fun _ => trivial⟩

abbrev signal (i : Fin n) := MeasurableSpace.comap (fun a => report hr a i) inferInstance

omit [NeZero n] in
lemma signal_le (i : Fin n) :
    signal hr i ≤ (inferInstance : MeasurableSpace (α × Fin n)) :=
  (measurable_of_finite (fun a => report hr a i)).comap_le


omit [NeZero n] in
theorem realised (hn : 0 < n) (hs : Success n p) : FiniteAttains n p := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨α,_,w,b,l,h₀,h₁,hr,ht⟩ := hs
  let μ : Measure (α × Fin n) := atomicLaw (mass n w)
  let B := fun a : α × Fin n => b a.1
  let E := B ⁻¹' ({1} : Set ℝ)
  have hm : MeasurableSet E := trivial
  have he : bit E=B := by
    funext a
    have hu : B a=0 ∨ B a=1 := (hr a.1).1
    rcases hu with h|h <;> simp [bit,E,h,Set.indicator]
  have hh : ∀ᵐ a ∂μ, report hr a = reports μ B (signal hr) a := by
    have hu : ∀ᵐ a ∂μ, ∀ i, report hr a i = μ[B|signal hr i] a := by
      apply Filter.eventually_all.mpr
      intro i
      exact posterior_of_test (a := B) (r := fun a => report hr a i)
        (mass_nn h₀) (mass_total h₁) (rotated_test hr ht i)
    filter_upwards [hu] with a ha
    exact funext ha
  have hp : (∫ a, B a ∂μ)=p := by
    rw [law_integral (mass_nn h₀) (mass_total h₁)]
    change (∑ a, mass n w a * b a.1)=p
    rw [average_row,forced_prior hn hr ht]
    field_simp
  let _ : IsProbabilityMeasure μ := law_prob (mass_nn h₀) (mass_total h₁)
  refine ⟨α × Fin n,inferInstance,inferInstance,μ,E,signal hr,inferInstance,hm,?_,signal_le hr,?_⟩
  · rw [← bit_mean hm,he,hp]
  rw [he]
  have hb : ∀ᵐ a ∂μ, B a=0 ∨ B a=1 := Filter.Eventually.of_forall fun a => (hr a.1).1
  apply (upper_iff (signal_le hr) Integrable.of_finite hb hp).2.mpr
  filter_upwards [hh] with a ha
  rw [← ha,report_sum,Fintype.card_fin]
  unfold B
  ring

end Belief.Odd
