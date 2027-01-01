-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketBox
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

theorem bill_integrable (hc : MarkCut L ψ) {p : Family n} (hp : ∀ J, Factor J (p J))
    (hu : Continuous u) (S : Finset (Idx n)) (i : Idx n) :
    Measurable (bill L ψ p u S i) ∧ Integrable (bill L ψ p u S i) (πN n) := by
  obtain ⟨M, hM⟩ := reward_box hc hp S i
  have hsq : Continuous (fun x : Gas n => u x ^ 2) := by
    simp only [pow_two]
    exact hu.mul hu
  have hmeas : Measurable (bill L ψ p u S i) := by
    unfold bill
    exact hsq.measurable.mul hM.meas
  have hint : Integrable (fun x : Gas n => u x ^ 2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hsq 1)
  refine ⟨hmeas, ?_⟩
  refine (hint.mul_const M).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨h0, hle⟩ := Set.mem_Icc.mp (hM.bound x)
  change ‖u x ^ 2 * reward L ψ p S i x‖ ≤ u x ^ 2 * M
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

end Peel

end Landau
