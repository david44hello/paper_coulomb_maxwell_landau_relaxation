-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelBulk
public import Landau.MarkMaskSmooth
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

theorem bulk_integrals (hc : MarkCut L ψ) (hu : ContDiff ℝ ∞ u)
    {p : Idx n → Field n} (hp : Factor A p) :
    (Measurable (slowCharge u ψ A) ∧ Integrable (slowCharge u ψ A) (πN n)) ∧
    (Measurable (fun x => markEnergy A x * bulk u ψ A x) ∧
      Integrable (fun x => markEnergy A x * bulk u ψ A x) (πN n)) ∧
    (Measurable (fun x => bulk u ψ A x * total A p x) ∧
      Integrable (fun x => bulk u ψ A x * total A p x) (πN n)) := by
  have hcoord (i : Idx n) :
      Continuous (fun x : Gas n => ‖x i‖ ^ 2) := by
    have hi : Continuous (fun x : Gas n => x i) := continuous_apply i
    exact hi.norm.pow 2
  have hfast : Continuous (fastWeight ψ A) := by
    unfold fastWeight
    apply continuous_finsetProd
    intro i _
    exact continuous_const.sub ((hc.smooth.continuous.comp (hcoord i)).pow 2)
  have hslow : ContDiff ℝ ∞ (slowField u ψ A) := by
    unfold slowField
    exact hu.mul (slow_smooth hc A)
  have hcharge : Continuous (slowCharge u ψ A) := by
    unfold slowCharge
    refine hfast.mul ?_
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (rotation_cont hslow i j).norm.pow 2
  have henergy : Continuous (markEnergy A) := by
    unfold markEnergy
    apply continuous_finsetSum
    intro i _
    exact hcoord i
  have henergy_nonneg (x : Gas n) : 0 ≤ markEnergy A x := by
    unfold markEnergy
    exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)
  obtain ⟨hbm, hbi, hb⟩ := bulk_data hc hu.continuous A
  obtain ⟨M, hM⟩ := hp.total_box
  have hobs : Measurable (fun x => markEnergy A x * bulk u ψ A x) :=
    henergy.measurable.mul hbm
  have hscore : Measurable (fun x => bulk u ψ A x * total A p x) :=
    hbm.mul hM.meas
  refine ⟨⟨hcharge.measurable, ?_⟩, ⟨hobs, ?_⟩, ⟨hscore, ?_⟩⟩
  · exact memLp_one_iff_integrable.mp (shell_bounded hcharge 1)
  · have hdom : Integrable (fun x => markEnergy A x * u x ^ 2) (πN n) :=
      memLp_one_iff_integrable.mp
        (shell_bounded (henergy.mul (hu.continuous.pow 2)) 1)
    refine hdom.mono' hobs.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖markEnergy A x * bulk u ψ A x‖ ≤ markEnergy A x * u x ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (henergy_nonneg x) (hb x).1)]
    exact mul_le_mul_of_nonneg_left (hb x).2 (henergy_nonneg x)
  · refine (hbi.mul_const M).mono' hscore.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖bulk u ψ A x * total A p x‖ ≤ bulk u ψ A x * M
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb x).1 (hM.bound x).1)]
    exact mul_le_mul_of_nonneg_left (hM.bound x).2 (hb x).1

end Peel

end Landau
