-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

theorem ratio_valid (hu : Window R b B u) (i : I) (hs : 0 < size R)
    (hm : Measurable (row i u))
    (hb : ∀ x, Integrable (fun t : V => u (Function.update x i t)) volume ∧
      (x ∈ Peel.cube R → row i u x ∈ Icc (b*size R) (B*size R))) :
    Valid R b B i (ratio i u) ∧
      ∀ x, u x = collapse R i u x * size R * ratio i u x := by
  have hd : 0 < b * size R := mul_pos hu.lower hs
  have hzero : (0 : I → V) ∈ Peel.cube R := by
    intro j
    change ‖(0 : V)‖ ≤ R
    rw [norm_zero]
    exact hu.positive.le
  have hB : 0 ≤ B :=
    hu.lower.le.trans ((hu.bounded _ hzero).1.trans (hu.bounded _ hzero).2)
  have hrow : ∀ x ∈ Peel.cube R, 0 < row i u x := by
    intro x hx
    exact hd.trans_le ((hb x).2 hx).1
  refine ⟨⟨hu.meas.div hm, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold ratio
    by_cases hx : x ∈ Peel.cube R
    · exact div_nonneg (hu.lower.le.trans (hu.bounded x hx).1) (hrow x hx).le
    · simp [hu.vanish x hx]
  · intro x
    unfold ratio
    by_cases hx : x ∈ Peel.cube R
    · calc
        u x / row i u x ≤ B / row i u x :=
          div_le_div_of_nonneg_right (hu.bounded x hx).2 (hrow x hx).le
        _ ≤ B / (b * size R) :=
          div_le_div_of_nonneg_left hB hd ((hb x).2 hx).1
    · rw [hu.vanish x hx, zero_div]
      exact div_nonneg hB hd.le
  · intro x
    have hupdate (t s : V) :
        Function.update (Function.update x i t) i s = Function.update x i s := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    have hrow_update (t : V) :
        row i u (Function.update x i t) = row i u x := by
      simp only [row, hupdate]
    simp only [ratio, hrow_update, div_eq_mul_inv]
    refine ⟨(hb x).1.mul_const ((row i u x)⁻¹), ?_⟩
    rw [integral_mul_const]
    change row i u x * (row i u x)⁻¹ ≤ 1
    by_cases hr : row i u x = 0
    · simp [hr]
    · simp [mul_inv_cancel₀ hr]
  · intro x
    by_cases hx : x ∈ Peel.cube R
    · unfold collapse ratio
      rw [Set.indicator_of_mem hx, div_mul_cancel₀ _ hs.ne',
        mul_comm (row i u x), div_mul_cancel₀ _ (hrow x hx).ne']
    · simp [ratio, hu.vanish x hx]

end Factorization

end Landau
