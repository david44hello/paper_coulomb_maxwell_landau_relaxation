-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.MarkBorel
public import Landau.MarkPos
public import Landau.MarkDecompose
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

theorem bulk_data (hc : MarkCut L ψ) (hu : Continuous u) (A : Finset (Idx n)) :
    Measurable (bulk u ψ A) ∧ Integrable (bulk u ψ A) (πN n) ∧
    (∀ x, bulk u ψ A x ∈ Icc (0:ℝ) (u x ^ 2)) := by
  have hsq : Continuous (squareData u) := hu.pow 2
  have hm : Measurable (bulk u ψ A) :=
    (mark_meas hc hsq.measurable A).1
  have hb : ∀ x, bulk u ψ A x ∈ Icc (0:ℝ) (u x ^ 2) := by
    intro x
    have h0 := sq_nonneg (u x)
    unfold bulk sector
    by_cases hx : x ∈ admissible A
    · rw [Set.indicator_of_mem hx]
      have hp := mark_prob hc x A
      exact ⟨mul_nonneg h0 hp.1, mul_le_of_le_one_right h0 hp.2⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, h0⟩
  refine ⟨hm, ?_, hb⟩
  have hi : Integrable (squareData u) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hsq 1)
  refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

theorem bulk_weight (hc : MarkCut L ψ) (A : Finset (Idx n)) (v : Gas n) :
    fastWeight ψ A v ∈ Icc (0 : ℝ) 1 := by
  have h0 : ∀ i : Idx n, 0 ≤ 1 - ψ (‖v i‖^2)^2 := by
    intro i
    have h := hc.between (‖v i‖^2)
    rw [pow_two (ψ (‖v i‖^2))]
    exact sub_nonneg.mpr ((mul_le_of_le_one_right h.1 h.2).trans h.2)
  unfold fastWeight
  constructor
  · exact Finset.prod_nonneg fun i _ => h0 i
  · induction A using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (mul_le_of_le_one_right (h0 i) ih).trans
        (sub_le_self 1 (sq_nonneg (ψ (‖v i‖^2))))

theorem bulk_slice (r : Frame A k) (u : Field n) (ψ : ℝ → ℝ) (a : Data A)
    (ha : observed a ≤ 3/2 * Count n) (y : Gas k) :
    bulk u ψ A (fill r a y) = fastWeight ψ A (fill r a 0) *
      (slowField u ψ A (fill r a y)) ^ 2 := by
  have hx : fill r a y ∈ admissible A := by
    change markEnergy A (fill r a y) ≤ 3/2 * Count n
    rw [r.load_fill]
    exact ha
  have hw : fastWeight ψ A (fill r a y) = fastWeight ψ A (fill r a 0) := by
    unfold fastWeight
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp only [fill, dif_pos hi]
  unfold bulk sector
  rw [Set.indicator_of_mem hx, mask_decomposition]
  change u (fill r a y) ^ 2 *
      (fastWeight ψ A (fill r a y) * slowMask ψ A (fill r a y) ^ 2) =
    fastWeight ψ A (fill r a 0) *
      (u (fill r a y) * slowMask ψ A (fill r a y)) ^ 2
  rw [hw, mul_pow]
  ring

end Peel

end Landau
