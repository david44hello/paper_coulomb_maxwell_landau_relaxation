-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private lemma extension_cutoff {s t : Set (Gas n)}
    (hs : IsClosed s) (ht : IsOpen t) (hst : s ⊆ t) :
    ∃ χ : Gas n → ℝ, ContDiff ℝ 1 χ ∧ Function.support χ = t ∧
      ∀ y ∈ s, χ y = 1 := by
  obtain ⟨χ, hχ⟩ :=
    exists_contDiff_support_eq_eq_one_iff (by assumption) (by assumption) hst
  have hd : ContDiff ℝ ∞ χ := by tauto
  have he : Function.support χ = t := by tauto
  refine ⟨χ, hd.of_le (by simp), he, ?_⟩
  intro y hy
  grind

theorem extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Gas n → E} (hf : ∀ x ∈ shell n, ContDiffAt ℝ 1 f x) :
    ∃ F : Gas n → E, ContDiff ℝ 1 F ∧ ∀ x ∈ shell n, F =ᶠ[𝓝 x] f := by
  let good : Set (Gas n) := {y | ContDiffAt ℝ 1 f y}
  have hgood : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    change ContDiffAt ℝ 1 f y at hy
    change ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 f z
    apply hy.eventually <;> simp
  have hsub : shell n ⊆ good := fun y hy => hf y hy
  have hclosed : IsClosed (shell n) := (shell_compact n).isClosed
  obtain ⟨W, hW, hsW, hWgood⟩ :
      ∃ W : Set (Gas n), IsOpen W ∧ shell n ⊆ W ∧ closure W ⊆ good := by
    apply normal_exists_closure_subset <;> assumption
  obtain ⟨U, hU, hsU, hUW⟩ :
      ∃ U : Set (Gas n), IsOpen U ∧ shell n ⊆ U ∧ closure U ⊆ W := by
    apply normal_exists_closure_subset <;> assumption
  obtain ⟨χ, hχ, hsupp, hone⟩ :=
    extension_cutoff isClosed_closure hW hUW
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ closure W
    · have hfy : ContDiffAt ℝ 1 f y := hWgood hy
      exact hχ.contDiffAt.smul hfy
    · have hout : (closure W)ᶜ ∈ 𝓝 y :=
        isClosed_closure.isOpen_compl.mem_nhds hy
      have hzero : (fun z => χ z • f z) =ᶠ[𝓝 y] (fun _ => (0 : E)) := by
        filter_upwards [hout] with z hz
        have hχz : χ z = 0 := by
          by_contra hne
          have hzW : z ∈ Function.support χ := hne
          rw [hsupp] at hzW
          exact hz (subset_closure hzW)
        simp [hχz]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro y hy
    filter_upwards [hU.mem_nhds (hsU hy)] with z hz
    simp [hone z (subset_closure hz)]

end SphereCalculus

end Landau
