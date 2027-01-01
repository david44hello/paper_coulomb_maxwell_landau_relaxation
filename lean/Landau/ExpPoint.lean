-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem cluster_power {α k : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (hk : 1+4/α < k) :
    0 < 2*α*(k-(1+4/α))/(2+α) ∧
    2*α*(k-(1+4/α))/(2+α) = α*((2*k-2)/(2+α)) - 8/(2+α) ∧
    Tendsto (fun R : ℝ => R ^ (2*α*(k-(1+4/α))/(2+α))) atTop atTop := by
  have hgap : 0 < k - (1 + 4 / α) := sub_pos.mpr hk
  have hp : 0 < 2*α*(k-(1+4/α))/(2+α) := by
    positivity
  refine ⟨hp, ?_, tendsto_rpow_atTop hp⟩
  field_simp <;> ring

theorem exponents_critical {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) :
    1 + |(-2-α)|/2 < 1 + α/2 + 2/α ∧
    1 + α/2 + 2/α < 1 + 4/α ∧
    (2*(1 + α/2 + 2/α)-2- |(-2-α)|)/ |(-2-α)| =
      (4-2*α)/(α*(2+α)) := by
  have habs : |(-2-α)| = 2 + α := by
    rw [abs_of_neg (show -2 - α < 0 by linarith)]
    ring
  rw [habs]
  refine ⟨?_, ?_, ?_⟩
  · field_simp <;> nlinarith
  · field_simp <;> nlinarith [mul_le_mul_of_nonneg_left ha1 ha.le]
  · field_simp <;> ring

theorem cdh_comparison {l : ℝ} (hl : 5 < l) :
    (l-5)/3 - (2*l^2-25*l+57)/(9*(l-2)) = (l^2+4*l-27)/(9*(l-2)) ∧
    (2*l^2-25*l+57)/(9*(l-2)) < (l-5)/3 := by
  have hd : 0 < l - 2 := by linarith
  have heq :
      (l-5)/3 - (2*l^2-25*l+57)/(9*(l-2)) =
        (l^2+4*l-27)/(9*(l-2)) := by
    field_simp <;> ring
  refine ⟨heq, sub_pos.mp ?_⟩
  rw [heq]
  exact div_pos (by nlinarith [sq_nonneg (l - 5)]) (by positivity)

end Landau
