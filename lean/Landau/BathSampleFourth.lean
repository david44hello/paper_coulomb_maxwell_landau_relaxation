-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathFraction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem fourth_mix (hr : 2 ≤ R)
    {D : ℝ} (hd : 0 < D)
    (hg : ∀ s : ℝ, 0 < s → Integrable (fun v => ‖v‖^4 * gas s v) volume ∧
      (∫ v, ‖v‖^4 * gas s v) ≤ D*s^4) :
    Integrable (fun v => ‖v‖^4 * sample R v) volume ∧
    (∫ v, ‖v‖^4 * sample R v) ≤ 2*D*R^2 := by
  have hR : 0 < R := by linarith
  obtain ⟨hpos, hlt, hle, _⟩ := fraction_bounds hr
  obtain ⟨hc, hcb⟩ := hg (1/2) (by norm_num)
  obtain ⟨hw, hwb⟩ := hg R hR
  have hci := hc.const_mul (1 - fraction R)
  have hwi := hw.const_mul (fraction R)
  have hsplit : (fun v : V => ‖v‖^4 * sample R v) =
      (fun v : V => (1 - fraction R) * (‖v‖^4 * gas (1/2) v) +
        fraction R * (‖v‖^4 * gas R v)) := by
    funext v
    unfold sample cool warm
    ring
  have hsmall : (1 - fraction R) * (1/2 : ℝ)^4 ≤ R^2 := by
    nlinarith [sq_nonneg (R - 2)]
  have hlarge : fraction R * R^2 ≤ 1 := by
    calc
      _ ≤ (R^2)⁻¹ * R^2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg R)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  rw [hsplit]
  refine ⟨hci.add hwi, ?_⟩
  rw [integral_add hci hwi, integral_const_mul, integral_const_mul]
  calc
    _ ≤ (1 - fraction R) * (D * (1/2 : ℝ)^4) +
        fraction R * (D * R^4) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hcb (sub_nonneg.mpr hlt.le))
        (mul_le_mul_of_nonneg_left hwb hpos.le)
    _ = D * ((1 - fraction R) * (1/2 : ℝ)^4) +
        (D * R^2) * (fraction R * R^2) := by ring
    _ ≤ D * R^2 + (D * R^2) * 1 :=
      add_le_add
        (mul_le_mul_of_nonneg_left hsmall hd.le)
        (mul_le_mul_of_nonneg_left hlarge (by positivity))
    _ = 2 * D * R^2 := by ring

end Bath

end Landau
