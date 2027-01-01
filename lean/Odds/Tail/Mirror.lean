import Odds.Odd.Boundary

/-! Taking complements preserves the entire feasible set of variance values. -/
noncomputable section
namespace Belief.Tail
open Finset MeasureTheory
open scoped MeasureTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {p z : ℝ}

lemma variance_flip (r : ι → ℝ) :
    Odd.variance (fun i => 1-r i)=Odd.variance r := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he : Odd.mean (fun i => 1-r i)=1-Odd.mean r := by
    unfold Odd.mean
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  unfold Odd.variance
  rw [he]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma complement_possible (hn : 0 < n) (h : z ∈ Odd.possible n p) :
    z ∈ Odd.possible n (1-p) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Ω,mΩ,μ,E,info,hμ,hE,rfl,hf,rfl⟩ := h
  refine ⟨Ω,mΩ,μ,Eᶜ,info,hμ,hE.compl,?_,hf,?_⟩
  · rw [measureReal_compl hE,probReal_univ]
  have hb : Odd.bit Eᶜ=(fun _ => 1)-Odd.bit E := by
    funext ω
    by_cases hw : ω ∈ E <;> simp [Odd.bit,hw]
  have hi : Integrable (Odd.bit E) μ := (integrable_const _).indicator hE
  have he : ∀ᵐ ω ∂μ, ∀ i, Odd.reports μ (Odd.bit Eᶜ) info ω i=
      1-Odd.reports μ (Odd.bit E) info ω i := by
    apply Filter.eventually_all.mpr
    intro i
    have hu := condExp_sub (integrable_const (1:ℝ)) hi (info i)
    rw [condExp_const (hf i)] at hu
    rw [hb]
    exact hu
  apply integral_congr_ae
  filter_upwards [he] with ω hw
  rw [funext hw]
  exact variance_flip _

lemma feasible_mirror (hn : 0 < n) (p : ℝ) : Odd.possible n p=Odd.possible n (1-p) := by
  ext z
  refine ⟨complement_possible hn,fun h => ?_⟩
  simpa using complement_possible hn h

end Belief.Tail
