import Odds.Tail.Attain
import Odds.Tail.Mirror

/-!
The exact population variance for 2k+1 agents up to the first positive
prior at which the usual upper bound can be attained, and its mirror.
-/
noncomputable section
namespace Belief.Tail
open MeasureTheory

variable {k : ℕ} {p : ℝ}

theorem left_maximum (hk : 2 ≤ k) (hp : UnitInterval p)
    (hu : (k:ℝ)*(2*k+1)*p ≤ 1) :
    IsGreatest (Odd.possible (2*k+1) p) (value k p) := by
  refine ⟨attained k hp,?_⟩
  rintro z ⟨Ω,mΩ,μ,E,info,hμ,hE,rfl,hf,rfl⟩
  have ha : Integrable (Odd.bit E) μ := (integrable_const _).indicator hE
  have hb : ∀ᵐ ω ∂μ, Odd.bit E ω=0 ∨ Odd.bit E ω=1 :=
    Filter.Eventually.of_forall (Odd.bit_values E)
  have he := transfer (Fintype.card_fin (2*k+1))
    (parameter_ok (by exact_mod_cast hk) hp.1 hu) hf ha hb (Odd.bit_mean hE)
  rw [contact (by positivity) hp.1,Fintype.card_fin] at he
  push_cast at he
  rw [value,le_div_iff₀ (by positivity),mul_comm]
  exact he

theorem sharp (hk : 2 ≤ k) (hp : UnitInterval p)
    (hu : (k:ℝ)*(2*k+1)*min p (1-p) ≤ 1) :
    IsGreatest (Odd.possible (2*k+1) p) (value k (min p (1-p))) := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h] at hu ⊢
    exact left_maximum hk hp hu
  rw [min_eq_right h] at hu ⊢
  rw [feasible_mirror (by omega) p]
  exact left_maximum hk ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩ hu

theorem maximum {n : ℕ} (hn : n=2*k+1) (hk : 2 ≤ k)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (q : ℝ) (hq : q=min p (1-p))
    (hu : q ≤ 1/((k:ℝ)*n)) :
    IsGreatest (Odd.possible n p)
      (p*(1-p)/4-p*(1-p)*(1-(k:ℝ)*n*q)^2/(4*(n:ℝ)^2*(1+k*q)^2)) := by
  have hm : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq₀ : 0 ≤ q := by rw [hq]; exact le_min hp.1 (sub_nonneg.mpr hp.2)
  have he : q*(1-q)=p*(1-p) := by
    rw [hq]
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    ring
  have hle := (le_div_iff₀ (mul_pos hm hc)).mp hu
  subst n
  push_cast at hle ⊢
  have hs := sharp hk hp (by rw [← hq]; linarith only [hle])
  rw [← hq] at hs
  have hg := gap hm.le hq₀
  rw [he] at hg
  rw [← hg,sub_sub_cancel]
  exact hs

#print axioms maximum
#print axioms sharp
end Belief.Tail
