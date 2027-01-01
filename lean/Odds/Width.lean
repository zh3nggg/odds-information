import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Range of a finite nonempty family of reports. -/
noncomputable section
namespace Belief
open Finset

section Reports
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def width (r : ι → ℝ) :=
  univ.sup' univ_nonempty r - univ.inf' univ_nonempty r

theorem width_witness (r : ι → ℝ) :
    ∃ i j, (∀ k, r i ≤ r k) ∧ (∀ k, r k ≤ r j) ∧ width r = r j - r i := by
  obtain ⟨i, _, he⟩ := exists_mem_eq_inf' univ_nonempty r
  obtain ⟨j, _, hf⟩ := exists_mem_eq_sup' univ_nonempty r
  refine ⟨i, j, fun k => ?_, fun k => ?_, ?_⟩
  · exact he.ge.trans (inf'_le r (mem_univ k))
  · exact (le_sup' r (mem_univ k)).trans hf.le
  · rw [width, he, hf]

theorem width_endpoints (r : ι → ℝ) (i j : ι)
    (hi : ∀ k, r i ≤ r k) (hj : ∀ k, r k ≤ r j) : width r = r j - r i := by
  obtain ⟨_, _, hs, ht, he⟩ := width_witness r
  rw [he]
  exact congrArg₂ (· - ·) (le_antisymm (hj _) (ht _)) (le_antisymm (hs _) (hi _))

theorem width_flip (r : ι → ℝ) : width (fun i => 1 - r i) = width r := by
  obtain ⟨i, j, hi, hj, he⟩ := width_witness r
  rw [width_endpoints (fun k => 1 - r k) j i (fun k => sub_le_sub_left (hj k) _)
    (fun k => sub_le_sub_left (hi k) _), he]
  ring

theorem width_bound {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    width r ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i, j, hi, _, he⟩ := width_witness r
  rw [he]
  exact ⟨sub_nonneg.mpr (hi j), by linarith [(hr i).1, (hr j).2]⟩

end Reports
end Belief
