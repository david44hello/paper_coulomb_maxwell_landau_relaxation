-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage
public import Landau.RegularRecovery

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma pure_eq_regular_smooth (γ ε : ℝ) {v : Field n}
    (hv : ContDiff ℝ ∞ v) :
    ClosureForm.pure γ ε v = regularForm γ ε v := by
  have hg := smooth_in_graph hv
  rw [regular_unique hg (fun _ hg' => unique_rotation hg hg') γ ε]
  simp only [ClosureForm.pure, ellipticCore, ENNReal.ofReal_zero, zero_mul, add_zero]

theorem upper_regular (γ : ℝ) {ε : ℝ} (he : 0 < ε) (f : Field n) :
    relaxedForm (ClosureForm.pure γ ε) f ≤ regularForm γ ε f := by
  by_cases h : ∃ g : Flux n, InGraph f g
  · obtain ⟨g, hg⟩ := h
    obtain ⟨u, hs, hu, ht⟩ := regular_recovery he γ hg
    have hcost : (fun k => ClosureForm.pure γ ε (u k)) =
        (fun k => regularForm γ ε (u k)) := by
      funext k
      exact pure_eq_regular_smooth γ ε (hs k)
    unfold relaxedForm
    refine iInf_le_of_le ⟨u, hs, hu⟩ ?_
    change liminf (fun k => ClosureForm.pure γ ε (u k)) atTop ≤ regularForm γ ε f
    rw [hcost]
    exact ht.liminf_eq.le
  · have htop :
        (⨅ g : {G : Flux n // InGraph f G}, regularCost γ ε g.val) = ⊤ := by
      apply top_unique
      exact le_iInf fun g => False.elim (h ⟨g.val, g.property⟩)
    have hc : ENNReal.ofReal (Count n / 4) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos (count_pos n) (by norm_num))).ne'
    rw [regularForm, htop, ENNReal.mul_top hc]
    exact le_top

end ClosureForm

end Landau
