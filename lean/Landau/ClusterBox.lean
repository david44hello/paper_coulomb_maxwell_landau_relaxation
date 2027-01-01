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

private theorem innerBox_measurable (R δ a : ℝ) :
    MeasurableSet (innerBox R δ a) := by
  have hc (i : Fin 3) : Continuous (fun v : V => v i) := by
    fun_prop
  have h0 : IsClosed {v : V | |v 0 - R| ≤ a * δ / 2} :=
    isClosed_le ((hc 0).sub continuous_const).abs continuous_const
  have hi (i : Fin 3) : IsClosed {v : V | |v i| ≤ δ / 2} :=
    isClosed_le (hc i).abs continuous_const
  exact (h0.inter ((hi 1).inter (hi 2))).measurableSet

private def boxIntervals (R δ a : ℝ) (i : Fin 3) : Set ℝ :=
  if i = 0 then Icc (R - a * δ / 2) (R + a * δ / 2)
  else Icc (-(δ / 2)) (δ / 2)

private theorem innerBox_preimage (R δ a : ℝ) :
    (WithLp.toLp 2 : (Fin 3 → ℝ) → V) ⁻¹' innerBox R δ a =
      Set.univ.pi (boxIntervals R δ a) := by
  ext x
  change (|x 0 - R| ≤ a * δ / 2 ∧ |x 1| ≤ δ / 2 ∧ |x 2| ≤ δ / 2) ↔
    ∀ i ∈ (Set.univ : Set (Fin 3)), x i ∈ boxIntervals R δ a i
  constructor
  · rintro ⟨h0, h1, h2⟩ i _
    fin_cases i
    · change R - a * δ / 2 ≤ x 0 ∧ x 0 ≤ R + a * δ / 2
      obtain ⟨hl, hu⟩ := abs_le.mp h0
      constructor <;> linarith
    · exact abs_le.mp h1
    · exact abs_le.mp h2
  · intro hx
    have h0 : R - a * δ / 2 ≤ x 0 ∧ x 0 ≤ R + a * δ / 2 :=
      hx 0 (Set.mem_univ _)
    refine ⟨abs_le.mpr ?_, abs_le.mpr (hx 1 (Set.mem_univ _)),
      abs_le.mpr (hx 2 (Set.mem_univ _))⟩
    constructor <;> linarith [h0.1, h0.2]

open EuclideanSpace PiLp WithLp in
private theorem box_measurePreserving :
    MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → V) volume volume := by
  exact PiLp.volume_preserving_toLp (Fin 3)

private theorem boxIntervals_volume (h : Regime R δ a) :
    (∏ i : Fin 3, volume (boxIntervals R δ a i)).toReal = a * δ ^ 3 := by
  have hδ : 0 < δ := h.thin
  have hR : 0 < R := by linarith [h.large]
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hR hδ) h.scale
  have h0 : (volume (boxIntervals R δ a 0)).toReal = a * δ := by
    change (volume (Icc (R - a * δ / 2) (R + a * δ / 2))).toReal = a * δ
    rw [Real.volume_Icc,
      show R + a * δ / 2 - (R - a * δ / 2) = a * δ by ring,
      ENNReal.toReal_ofReal (mul_pos ha hδ).le]
  have h1 : (volume (boxIntervals R δ a 1)).toReal = δ := by
    change (volume (Icc (-(δ / 2)) (δ / 2))).toReal = δ
    rw [Real.volume_Icc, show δ / 2 - -(δ / 2) = δ by ring,
      ENNReal.toReal_ofReal hδ.le]
  have h2 : (volume (boxIntervals R δ a 2)).toReal = δ := h1
  rw [Fin.prod_univ_three]
  simp only [ENNReal.toReal_mul, h0, h1, h2]
  ring

theorem box_volume (h : Regime R δ a) :
    MeasurableSet (innerBox R δ a) ∧ volume.real (innerBox R δ a) = a * δ^3 := by
  have hm := innerBox_measurable R δ a
  refine ⟨hm, ?_⟩
  have hp := box_measurePreserving
  have hv : volume (innerBox R δ a) =
      ∏ i : Fin 3, volume (boxIntervals R δ a i) := by
    rw [← hp.map_eq, Measure.map_apply hp.measurable hm, innerBox_preimage]
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
      (Set.univ.pi (boxIntervals R δ a)) = _
    rw [Measure.pi_pi]
  change (volume (innerBox R δ a)).toReal = a * δ ^ 3
  rw [hv]
  exact boxIntervals_volume h

end Cluster

end Landau
