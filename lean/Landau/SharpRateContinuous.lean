-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs
public import Landau.SquareFields
public import Landau.FluxMeas
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma cross_neg_both (v w : V) :
    cross (-v) (-w) = cross v w := by
  change WithLp.toLp 2 ((-v.ofLp) ⨯₃ (-w.ofLp)) =
    WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

private lemma rotation_swap (u : Field n) (i j : Idx n) (x : Gas n) :
    rotation u j i x = rotation u i j x := by
  simpa only [rotation, neg_sub] using
    cross_neg_both (x i - x j) (grad u x i - grad u x j)

private lemma softCoeff_cont (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (i j : Idx n) : Continuous (softCoeff γ ε i j) := by
  unfold softCoeff
  apply Continuous.rpow
  · fun_prop
  · exact continuous_const
  · intro x
    left
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne'

theorem charge_int (hu : ContDiff ℝ ∞ u) (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (i j : Idx n) :
    Integrable (fun x => softCoeff γ ε i j x * ‖rotation u i j x‖^2) (πN n) ∧
    (∀ x, softCoeff γ ε i j x * ‖rotation u i j x‖^2 =
      softCoeff γ ε j i x * ‖rotation u j i x‖^2) := by
  constructor
  · have hr := rotation_cont hu i j
    have hc : Continuous (fun x : Gas n =>
        softCoeff γ ε i j x * ‖rotation u i j x‖^2) := by
      apply Continuous.mul (softCoeff_cont γ he i j)
      fun_prop
    exact memLp_one_iff_integrable.mp (shell_bounded hc 1)
  · intro x
    rw [rotation_swap u i j x]
    unfold softCoeff
    rw [norm_sub_rev (x i) (x j)]

end Sharp

end Landau
