-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell
public import Landau.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem maxwell_trajectory {n : ℕ} (hn : 4 ≤ n) {C : ℝ} (hc : 0 < C)
    (mlsi : MaxwellLSI C) {F : ℝ → Field n}
    (hd : ∀ s, 0 ≤ s → Density (πN n) (F s) ∧ FiniteH (πN n) (F s))
    (hl : Balance (fun s => h (πN n) (F s)) (fun s => production 0 (F s)))
    {t : ℝ} (ht : 0 ≤ t) :
    h (πN n) (F t) ≤ exp (-(C⁻¹ * t)) * h (πN n) (F 0) := by
  apply hl.exponential (c := C⁻¹) (inv_nonneg.mpr hc.le) ht
  refine Filter.Eventually.of_forall fun s hs _ => ?_
  obtain ⟨hden, hfin⟩ := hd s hs
  have he : F s ∘ affine 0 1 = F s := by
    funext x
    change F s (affine 0 1 x) = F s x
    apply congrArg (F s)
    funext i
    simp [affine]
  have hm := mlsi n hn 0 1 zero_lt_one (F s)
  rw [he] at hm
  have hls := hm hden
  rw [entropy, if_pos hfin] at hls
  calc
    ENNReal.ofReal (C⁻¹ * h (πN n) (F s)) =
        ENNReal.ofReal (C⁻¹) * ENNReal.ofReal (h (πN n) (F s)) :=
      ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)
    _ ≤ ENNReal.ofReal (C⁻¹) * (ENNReal.ofReal C * production 0 (F s)) :=
      mul_le_mul_of_nonneg_left hls (by positivity)
    _ = production 0 (F s) := by
      rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hc,
        mul_comm (ENNReal.ofReal C)⁻¹,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne'
          ENNReal.ofReal_ne_top, one_mul]

end Landau
