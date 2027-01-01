-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.NormalDensity
public import Landau.FluxMeas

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

theorem charge_integrable (γ : ℝ) (hu : ContDiff ℝ ∞ u) (S : Finset (Idx n)) :
    (Measurable (hotCharge γ u S) ∧ Integrable (hotCharge γ u S) (πN n)) ∧
    Integrable (fullCharge γ (rotation u)) (πN n) := by
  have hpair (i j : Idx n) :
      Continuous (fun x : Gas n => pairCharge γ (rotation u) x i j) := by
    unfold pairCharge
    apply Continuous.mul
    · apply Continuous.rpow
      · fun_prop
      · exact continuous_const
      · intro x
        left
        positivity
    · exact (rotation_cont hu i j).norm.pow 2
  have hsum (T : Finset (Idx n)) :
      Continuous (fun x : Gas n =>
        ∑ i ∈ T, ∑ j ∈ T, pairCharge γ (rotation u) x i j) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact hpair i j
  have hhot : Continuous (hotCharge γ u S) := hsum S
  have hfull : Continuous (fullCharge γ (rotation u)) := hsum Finset.univ
  exact ⟨⟨hhot.measurable, memLp_one_iff_integrable.mp (shell_bounded hhot 1)⟩,
    memLp_one_iff_integrable.mp (shell_bounded hfull 1)⟩

end Peel

end Landau
