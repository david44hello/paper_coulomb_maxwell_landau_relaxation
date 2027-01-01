-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem slow_pair {v w : V} {L : ℝ} (hv : ‖v‖^2 ≤ 2*L) (hw : ‖w‖^2 ≤ 2*L) :
    ‖v-w‖^2 ≤ 8*L := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (v - w)) (norm_sub_le v w) 2
  nlinarith [sq_nonneg (‖v‖ - ‖w‖)]

theorem fast_pair {v w : V} {L : ℝ} (hL : 0 < L)
    (hv : L < ‖v‖^2) (hw : ‖w‖^2 ≤ L/4) (u : V) :
    L/8 ≤ ‖v-u‖^2 + ‖w-u‖^2 := by
  have htri : ‖v‖ ≤ ‖v - u‖ + ‖w - u‖ + ‖w‖ := by
    have hu := norm_sub_norm_le u w
    rw [norm_sub_rev u w] at hu
    linarith only [norm_sub_norm_le v u, hu]
  have hsq := pow_le_pow_left₀ (norm_nonneg v) htri 2
  nlinarith [sq_nonneg (‖v - u‖ + ‖w - u‖ - ‖w‖),
    sq_nonneg (‖v - u‖ - ‖w - u‖)]

theorem tuple_energy_tail {ι : Type} [Fintype ι] (E : ι → ℝ) (hn : Fintype.card ι = 7)
    (he : ∀ i, 0 ≤ E i) {L : ℝ} (hL : L < ∑ i, E i) :
    (∑ i, E i) ≤ 7 * ∑ i, if L/7 < E i then E i else 0 := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ, hn]
    decide
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ E hne
  have hsum : (∑ j, E j) ≤ 7 * E i := by
    calc
      (∑ j, E j) ≤ ∑ _j : ι, E i :=
        Finset.sum_le_sum (fun j hj => hmax j hj)
      _ = 7 * E i := by
        simp [Finset.sum_const, nsmul_eq_mul, hn]
  have hiL : L / 7 < E i := by
    linarith
  let f : ι → ℝ := fun j => if L / 7 < E j then E j else 0
  have hf : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ f j := by
    intro j _
    dsimp [f]
    split
    · exact he j
    · exact le_rfl
  have hsingle : E i ≤ ∑ j, f j := by
    calc
      E i = f i := by simp [f, hiL]
      _ ≤ ∑ j, f j := Finset.single_le_sum hf hi
  exact hsum.trans (mul_le_mul_of_nonneg_left hsingle (by norm_num))

end Landau
