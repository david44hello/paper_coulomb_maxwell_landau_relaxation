-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormDissipation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- On smooth functions the regularized form is at most the elliptic energy. -/
private lemma regular_le_elliptic {n : ℕ} (γ ε δ : ℝ) {f : Field n}
    (hf : ContDiff ℝ ∞ f) :
    regularForm γ ε f ≤ ellipticCore γ ε δ f := by
  have hinf : (⨅ g : {G : Flux n // InGraph f G}, regularCost γ ε g.val) ≤
      regularCost γ ε (rotation f) :=
    iInf_le (fun g : {G : Flux n // InGraph f G} => regularCost γ ε g.val)
      ⟨rotation f, smooth_in_graph hf⟩
  unfold regularForm ellipticCore
  exact le_trans (mul_le_mul' le_rfl hinf) le_self_add

theorem elliptic_order {n : ℕ} {γ ε δ : ℝ} (hl : lscForm (regularForm (n := n) γ ε)) :
    ∀ f : Field n, MemLp f 2 (πN n) →
      regularForm γ ε f ≤ relaxedForm (ellipticCore γ ε δ) f := by
  intro f hf
  unfold relaxedForm
  refine le_iInf fun u => ?_
  have hlow : regularForm γ ε f ≤
      liminf (fun k => regularForm γ ε (u.val k)) atTop :=
    hl u.val f (fun k => shell_bounded (u.property.1 k).continuous 2) hf u.property.2
  refine hlow.trans ?_
  exact liminf_le_liminf
    (Eventually.of_forall fun k => regular_le_elliptic γ ε δ (u.property.1 k))

end Landau
