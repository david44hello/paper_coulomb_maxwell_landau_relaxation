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

theorem Regime.bounds (h : Regime R δ a) :
    0 < R ∧ 0 < a ∧ δ ≤ a ∧ δ ≤ 1 := by
  have hd : δ ≤ a := by
    calc
      δ = 1 * δ := (one_mul _).symm
      _ ≤ R * δ := mul_le_mul_of_nonneg_right (by linarith [h.large]) h.thin.le
      _ ≤ a := h.scale
  exact ⟨by linarith [h.large], h.thin.trans_le hd, hd, by linarith [h.aspect]⟩

private theorem norm_pole_eq_radius (hR : 0 ≤ R) :
    ‖pole R‖ = R := by
  rw [pole, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
  simp [axis]

private theorem pole_expansion (hR : 0 ≤ R) (v : V) :
    ‖v‖^2 = ‖v - pole R‖^2 + 2*R*v 0 - R^2 := by
  have haxis : inner ℝ v (axis 0) = v 0 := by
    change (∑ i : Fin 3, inner ℝ (v i)
      ((Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) i)) = v 0
    simp [Pi.single_apply, Real.inner_apply, ite_mul, mul_ite]
  have hi : inner ℝ v (pole R) = R * v 0 := by
    rw [pole, inner_smul_right, haxis]
  rw [norm_sub_sq_real, hi, norm_pole_eq_radius hR]
  ring

theorem slab_size (h : Regime R δ a) {v : V} (hv : v ∈ slab R δ a) :
    R/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2*R := by
  obtain ⟨hr, _, _, hd⟩ := h.bounds
  have hb := (abs_norm_sub_norm_le v (pole R)).trans hv.1
  rw [norm_pole_eq_radius hr.le] at hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor <;> linarith [h.large]

private theorem slab_sq_sub_le (h : Regime R δ a) {v w : V}
    (hv : v ∈ slab R δ a) (hw : w ∈ slab R δ a) :
    ‖v‖^2 - ‖w‖^2 ≤ 16*R*a*δ := by
  obtain ⟨hr, ha, hda, _⟩ := h.bounds
  have hd : δ ≤ R * a := by
    calc
      δ ≤ a := hda
      _ = 1 * a := (one_mul _).symm
      _ ≤ R * a := mul_le_mul_of_nonneg_right (by linarith [h.large]) ha.le
  have hd2 : δ * δ ≤ R * a * δ :=
    mul_le_mul_of_nonneg_right hd h.thin.le
  have hv2 : ‖v - pole R‖^2 ≤ (2*δ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv.1 2
  have hcoord : v 0 - w 0 ≤ 4*a*δ := by
    linarith [(abs_le.mp hv.2).2, (abs_le.mp hw.2).1]
  have hcoordR := mul_le_mul_of_nonneg_left hcoord hr.le
  rw [pole_expansion hr.le v, pole_expansion hr.le w]
  nlinarith only [hv2, sq_nonneg ‖w - pole R‖, hcoordR, hd2, sq_nonneg δ]

theorem slab_pair (h : Regime R δ a) {v w : V} (hv : v ∈ slab R δ a) (hw : w ∈ slab R δ a) :
    ‖v-w‖ ≤ 4*δ ∧ |‖v‖^2 - ‖w‖^2| ≤ 16*R*a*δ := by
  constructor
  · have ht := dist_triangle v (pole R) w
    rw [dist_comm (pole R) w] at ht
    simp only [dist_eq_norm] at ht
    linarith [hv.1, hw.1]
  · apply abs_le.mpr
    constructor
    · linarith [slab_sq_sub_le h hw hv]
    · exact slab_sq_sub_le h hv hw

end Cluster

end Landau
