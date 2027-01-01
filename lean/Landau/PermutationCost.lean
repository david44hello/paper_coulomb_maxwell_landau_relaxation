-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem pc_measurable {n : ℕ} (e : Equiv.Perm (Idx n)) :
    Measurable (fun v : Gas n => v ∘ e) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (e i)

private theorem pc_embedding {n : ℕ} (e : Equiv.Perm (Idx n)) :
    MeasurableEmbedding (fun v : Gas n => v ∘ e) := by
  let E : Gas n ≃ᵐ Gas n :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := fun v => funext fun i => congrArg v (e.apply_symm_apply i)
      right_inv := fun v => funext fun i => congrArg v (e.symm_apply_apply i)
      measurable_toFun := pc_measurable e
      measurable_invFun := pc_measurable e.symm }
  exact E.measurableEmbedding

private theorem pc_sum {n : ℕ} (e : Equiv.Perm (Idx n)) (P : Idx n → Idx n → ℝ≥0∞) :
    ∑ i, ∑ j, P (e.symm i) (e.symm j) = ∑ i, ∑ j, P i j :=
  (Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp e.symm (fun b => P (e.symm i) b)).trans
    (Equiv.sum_comp e.symm (fun a => ∑ b, P a b))

private theorem pc_term {n : ℕ} (e : Equiv.Perm (Idx n)) (γ : ℝ) (g : Flux n)
    (i j : Idx n) :
    ∫⁻ x, pairWeight γ (x i - x j) *
        ENNReal.ofReal (‖g (e.symm i) (e.symm j) (x ∘ e)‖ ^ 2) ∂πN n =
      ∫⁻ x, pairWeight γ (x (e.symm i) - x (e.symm j)) *
        ENNReal.ofReal (‖g (e.symm i) (e.symm j) x‖ ^ 2) ∂πN n := by
  have key := (gas_permute e).lintegral_comp_emb (pc_embedding e)
    (fun y : Gas n => pairWeight γ (y (e.symm i) - y (e.symm j)) *
      ENNReal.ofReal (‖g (e.symm i) (e.symm j) y‖ ^ 2))
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using key

theorem permute_cost {n : ℕ} (e : Equiv.Perm (Idx n)) (γ : ℝ) (g : Flux n) :
    cost γ (fun i j x => g (e.symm i) (e.symm j) (x ∘ e)) = cost γ g := by
  have key : (∑ i, ∑ j, ∫⁻ x, pairWeight γ (x i - x j) *
        ENNReal.ofReal (‖g (e.symm i) (e.symm j) (x ∘ e)‖ ^ 2) ∂πN n) =
      ∑ i, ∑ j, ∫⁻ x, pairWeight γ (x i - x j) *
        ENNReal.ofReal (‖g i j x‖ ^ 2) ∂πN n :=
    (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => pc_term e γ g i j).trans
      (pc_sum e (fun a b => ∫⁻ x, pairWeight γ (x a - x b) *
        ENNReal.ofReal (‖g a b x‖ ^ 2) ∂πN n))
  exact congrArg
    (fun s : ℝ≥0∞ => ENNReal.ofReal (2 / (Count n * (Count n - 1))) * s) key

end Landau
