-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem symmetric_integral {K : V → V → ℝ} {Q : V × V → ℝ≥0∞} {B C : ℝ}
    (hm : Measurable (fun z : V × V => K z.1 z.2))
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : (∫⁻ z : V × V, ENNReal.ofReal (K z.1 z.2) ∂(volume.prod volume)) ≤ ENNReal.ofReal B)
    (hq : ∀ v w, Q (v,w) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (K v w) + ENNReal.ofReal (K w v))) :
    2 * (∫⁻ z, Q z ∂(volume.prod volume)) ≤ ENNReal.ofReal (4 * C * B) := by
  let F : V × V → ℝ≥0∞ := fun z => ENNReal.ofReal (K z.1 z.2)
  have hF : Measurable F := hm.ennreal_ofReal
  have hswap : (∫⁻ z : V × V, F z.swap ∂(volume.prod volume)) =
      ∫⁻ z : V × V, F z ∂(volume.prod volume) := by
    first
    | apply lintegral_prod_swap
    | symm
      apply lintegral_prod_swap
  have hsum : (∫⁻ z : V × V, F z + F z.swap ∂(volume.prod volume)) ≤
      ENNReal.ofReal B + ENNReal.ofReal B := by
    rw [lintegral_add_left hF, hswap]
    exact add_le_add hb hb
  calc
    _ ≤ 2 * (∫⁻ z : V × V, ENNReal.ofReal C * (F z + F z.swap)
          ∂(volume.prod volume)) := by
      refine mul_le_mul_of_nonneg_left (lintegral_mono ?_) bot_le
      rintro ⟨v, w⟩
      exact hq v w
    _ = 2 * (ENNReal.ofReal C *
          (∫⁻ z : V × V, F z + F z.swap ∂(volume.prod volume))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal C * (ENNReal.ofReal B + ENNReal.ofReal B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum bot_le) bot_le
    _ = ENNReal.ofReal (4 * C * B) := by
      rw [show (4 : ℝ) * C * B = 2 * (C * (B + B)) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul hC, ENNReal.ofReal_add hB hB]
      norm_num

end Bath

end Landau
