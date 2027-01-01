-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.PermutationGraph

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- One inequality: each graph element of `f` gives a permuted one of the same cost. -/
private theorem form_permutation_le {n : ℕ} (e : Equiv.Perm (Idx n)) (γ : ℝ) (f : Field n)
    (hcost : ∀ (e : Equiv.Perm (Idx n)) (g : Flux n),
      cost γ (fun i j x => g (e.symm i) (e.symm j) (x ∘ e)) = cost γ g) :
    form γ (fun x => f (x ∘ e)) ≤ form γ f := by
  unfold form
  refine mul_le_mul' le_rfl (le_iInf fun g => ?_)
  exact (iInf_le
    (fun G : {G : Flux n // InGraph (fun x => f (x ∘ e)) G} => cost γ G.val)
    ⟨_, permute_graph e g.property⟩).trans (hcost e g.val).le

theorem form_permutation {n : ℕ} (e : Equiv.Perm (Idx n)) (γ : ℝ) (f : Field n)
    (hcost : ∀ (e : Equiv.Perm (Idx n)) (g : Flux n),
      cost γ (fun i j x => g (e.symm i) (e.symm j) (x ∘ e)) = cost γ g) :
    form γ (fun x => f (x ∘ e)) = form γ f := by
  refine le_antisymm (form_permutation_le e γ f hcost) ?_
  have hback : (fun x : Gas n => f ((x ∘ e.symm) ∘ e)) = f := by
    funext x
    refine congrArg f ?_
    funext i
    exact congrArg x (e.symm_apply_apply i)
  have h : form γ (fun x : Gas n => f ((x ∘ e.symm) ∘ e)) ≤ form γ (fun x => f (x ∘ e)) :=
    form_permutation_le e.symm γ (fun x => f (x ∘ e)) hcost
  rwa [hback] at h

end Landau
