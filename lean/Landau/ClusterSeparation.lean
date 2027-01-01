-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem slab_cross_lower (h : Regime R δ a) {v w : V} {K : ℝ}
    (hv : R/2 ≤ ‖v‖) (hd : ‖v-w‖ ≤ 4*δ)
    (hdif : |‖v‖^2-‖w‖^2| ≤ 16*R*a*δ)
    (hK : 128 ≤ K) (hs : K*a*δ ≤ ‖v-w‖)
    (heid : ‖cross v w‖ ^ 2 = ‖v‖^2 * ‖v-w‖^2 - ((‖v‖^2-‖w‖^2 + ‖v-w‖^2)/2)^2) :
    R^2 * ‖v-w‖^2 / 8 ≤ ‖cross v w‖^2 := by
  have hR : 0 ≤ R := by linarith only [h.large]
  have hδ : 0 ≤ δ := h.thin.le
  have ha : 0 ≤ a := (mul_nonneg hR hδ).trans h.scale
  have hδ1 : δ ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right h.large hδ, h.scale, h.aspect]
  have hr : ‖v-w‖ ≤ R / 8 := by
    linarith only [hd, hδ1, h.large]
  have hr2 : ‖v-w‖^2 ≤ R * ‖v-w‖ / 8 := by
    calc
      ‖v-w‖^2 = ‖v-w‖ * ‖v-w‖ := sq _
      _ ≤ R / 8 * ‖v-w‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ = R * ‖v-w‖ / 8 := by ring
  have hsep : 128 * a * δ ≤ ‖v-w‖ :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK ha) hδ).trans hs
  have hdiff : |‖v‖^2 - ‖w‖^2| ≤ R * ‖v-w‖ / 8 := by
    calc
      |‖v‖^2 - ‖w‖^2| ≤ 16 * R * a * δ := hdif
      _ = R / 8 * (128 * a * δ) := by ring
      _ ≤ R / 8 * ‖v-w‖ :=
        mul_le_mul_of_nonneg_left hsep (by positivity)
      _ = R * ‖v-w‖ / 8 := by ring
  have hcorr :
      |(‖v‖^2 - ‖w‖^2 + ‖v-w‖^2) / 2| ≤ R * ‖v-w‖ / 8 := by
    rw [abs_le]
    constructor <;>
      linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2,
        hr2, sq_nonneg ‖v-w‖]
  have hcorr2 := pow_le_pow_left₀ (abs_nonneg _) hcorr 2
  rw [sq_abs] at hcorr2
  have hv2 := pow_le_pow_left₀ (show 0 ≤ R / 2 by positivity) hv 2
  have hmain := mul_le_mul_of_nonneg_right hv2 (sq_nonneg ‖v-w‖)
  rw [heid]
  nlinarith only [hmain, hcorr2, sq_nonneg (R * ‖v-w‖)]

end Cluster

end Landau
