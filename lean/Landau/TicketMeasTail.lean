-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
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

theorem block_integrable (L : ℝ) (hu : Continuous u) (S : Finset (Idx n)) :
    Measurable (fun x => hotTail L S x * u x ^ 2) ∧
    Integrable (fun x => hotTail L S x * u x ^ 2) (πN n) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [hotTail, Finset.sum_empty, zero_mul]
    have hzero : Continuous (fun _ : Gas n => (0 : ℝ)) := continuous_const
    exact ⟨hzero.measurable, memLp_one_iff_integrable.mp (shell_bounded hzero 1)⟩
  | @insert i s hi ih =>
    have hcoord : Continuous (fun x : Gas n => x i) := continuous_apply i
    have hsq : Continuous (fun x : Gas n => ‖x i‖ ^ 2) := hcoord.norm.pow 2
    let E : Set (Gas n) := {x | L / 7 < ‖x i‖ ^ 2}
    have hL : Continuous (fun _ : Gas n => L / 7) := continuous_const
    have hE : MeasurableSet E := (isOpen_lt hL hsq).measurableSet
    have hc : Continuous (fun x : Gas n => ‖x i‖ ^ 2 * u x ^ 2) :=
      hsq.mul (hu.pow 2)
    have hint : Integrable (fun x : Gas n => ‖x i‖ ^ 2 * u x ^ 2) (πN n) :=
      memLp_one_iff_integrable.mp (shell_bounded hc 1)
    have hstep : (fun x => hotTail L (insert i s) x * u x ^ 2) =
        (fun x => E.indicator (fun y => ‖y i‖ ^ 2 * u y ^ 2) x +
          hotTail L s x * u x ^ 2) := by
      funext x
      by_cases hx : L / 7 < ‖x i‖ ^ 2
      · rw [Set.indicator_of_mem (show x ∈ E from hx)]
        simp only [hotTail, Finset.sum_insert hi, if_pos hx, add_mul]
      · rw [Set.indicator_of_notMem (show x ∉ E from hx)]
        simp only [hotTail, Finset.sum_insert hi, if_neg hx, zero_add]
    rw [hstep]
    exact ⟨(hc.measurable.indicator hE).add ih.1, (hint.indicator hE).add ih.2⟩

end Peel

end Landau
