-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketPower
public import Landau.PeelDerivative
public import Landau.PeelReindex
public import Landau.FluxMeas
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma ticket_dirichlet_cont (hu : ContDiff ℝ ∞ u) :
    Continuous (dirichlet u) := by
  unfold dirichlet
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (rotation_cont hu i j).norm.pow 2

private lemma ticket_hotCharge_cont (γ : ℝ) (S : Finset (Idx n))
    (hu : ContDiff ℝ ∞ u) :
    Continuous (hotCharge γ u S) := by
  unfold hotCharge pairCharge
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul
  · apply Continuous.rpow_const
    · fun_prop
    · intro x
      left
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one)
  · exact (rotation_cont hu i j).norm.pow 2

private lemma ticket_charge_pointwise (r : Frame A 5) (a : Data A)
    (he : 6 ≤ 21 * variance 5 a) (hg : γ ≤ 0) (hγ : -4 ≤ γ)
    (hu : Differentiable ℝ u) {y : Gas 5} (hy : y ∈ shell 5) :
    (2*(21*variance 5 a))^(-(|γ|/2)) * dirichlet (u ∘ fill r a) y ≤
      4 * hotCharge γ u Aᶜ (fill r a y) := by
  unfold dirichlet hotCharge
  rw [← r.reindex_pair (pairCharge γ (rotation u) (fill r a y))]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [r.fill_rotation a u hu y i j, pairCharge, ← mul_assoc (4 : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (block_rpow r a hy he hg hγ i j) (sq_nonneg _)

theorem charge_average (r : Frame A 5) (a : Data A) (he : 6 ≤ 21 * variance 5 a)
    (hg : γ ≤ 0) (hγ : -4 ≤ γ) (hu : ContDiff ℝ ∞ u) :
    (2*(21*variance 5 a))^(-(|γ|/2)) * sqCost (u ∘ fill r a) ≤
      4 * avg r (hotCharge γ u Aᶜ) a := by
  have hd : Continuous (dirichlet (u ∘ fill r a)) :=
    ticket_dirichlet_cont (hu.comp (r.fill_smooth a))
  have hc : Continuous (fun y => hotCharge γ u Aᶜ (fill r a y)) :=
    (ticket_hotCharge_cont γ Aᶜ hu).comp (r.fill_smooth a).continuous
  unfold sqCost avg
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · exact memLp_one_iff_integrable.mp
      (shell_bounded (continuous_const.mul hd) 1)
  · exact memLp_one_iff_integrable.mp
      (shell_bounded (continuous_const.mul hc) 1)
  · filter_upwards [gas_shell 5] with y hy
    exact ticket_charge_pointwise r a he hg hγ (hu.differentiable (by simp)) hy

end Peel

end Landau
