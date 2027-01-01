import Odds.Calibration

/-!
A one-sided lattice cutoff closed under nonnegative finite sums.
The true rows move the cutoff forward by one lattice step.
-/
noncomputable section
namespace Belief.Odd
open Finset

abbrev UnitInterval (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1
def step (m : ℕ) (u : ℝ) : ℝ := 1/2-((m:ℝ)-1)*u
def multiple (d x : ℝ) : Prop := ∃ k : ℕ, x=(k:ℝ)*d
def cutoff (d : ℝ) (K : ℕ) (x : ℝ) : Prop := multiple d x ∨ (K:ℝ)*d ≤ x
def deficit (u x : ℝ) : ℝ := if x=1 then 0 else u-x

variable {ι : Type*} {d x y u : ℝ} {K : ℕ}

lemma zero_multiple (d : ℝ) : multiple d 0 := ⟨0,by simp⟩

lemma multiple_add (hx : multiple d x) (hy : multiple d y) : multiple d (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by rw [Nat.cast_add]; ring⟩

lemma cutoff_add (hx : cutoff d K x) (hy : cutoff d K y) (hn : 0 ≤ x) (hm : 0 ≤ y) :
    cutoff d K (x+y) := by
  rcases hx with ha|ha
  · rcases hy with hb|hb
    · exact Or.inl (multiple_add ha hb)
    exact Or.inr (by linarith)
  exact Or.inr (by linarith)

lemma cutoff_sum (s : Finset ι) (f : ι → ℝ)
    (hx : ∀ i ∈ s, cutoff d K (f i)) (hn : ∀ i ∈ s, 0 ≤ f i) :
    cutoff d K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Or.inl (zero_multiple d)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have hn' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hn i (mem_insert_of_mem hi)
    exact cutoff_add (hx a (mem_insert_self _ _))
      (ih (fun i hi => hx i (mem_insert_of_mem hi)) hn')
      (hn a (mem_insert_self _ _)) (sum_nonneg hn')

lemma cutoff_next (hx : cutoff d K x) : cutoff d (K+1) (d+x) := by
  rcases hx with ha|ha
  · exact Or.inl (multiple_add ⟨1,by simp⟩ ha)
  right
  push_cast
  linarith only [ha]

lemma measurable_multiple (d : ℝ) : MeasurableSet {x | multiple d x} := by
  have he : {x | multiple d x} = Set.range (fun k : ℕ => (k:ℝ)*d) := by
    ext x
    simp [multiple,eq_comm]
  rw [he]
  exact (Set.countable_range _).measurableSet

lemma measurable_cutoff (d : ℝ) (K : ℕ) : MeasurableSet {x | cutoff d K x} :=
  (measurable_multiple d).union measurableSet_Ici

lemma measurable_difference (d u : ℝ) (K : ℕ) : MeasurableSet {x | cutoff d K (u-x)} :=
  (measurable_const.sub measurable_id) (measurable_cutoff d K)

lemma measurable_or_one (d : ℝ) (K : ℕ) : MeasurableSet {x : ℝ | x=1 ∨ cutoff d K x} :=
  (measurableSet_singleton (1:ℝ)).union (measurable_cutoff d K)

end Belief.Odd
