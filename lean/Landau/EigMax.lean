-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem maximum (hd : Antitone d)
    (hs : ∀ v : V, (∑ i, inner ℝ (e i) v ^ 2) = ‖v‖ ^ 2)
    (h : ∀ v : V, M x v v = ∑ i, d i * inner ℝ (e i) v ^ 2)
    (h0 : M x (e 0) (e 0) = d 0) :
    largest M x = d 0 := by
  let v₀ : {v : V // ‖v‖ = 1} := ⟨e 0, e.orthonormal.1 0⟩
  letI : Nonempty {v : V // ‖v‖ = 1} := ⟨v₀⟩
  let f : {v : V // ‖v‖ = 1} → ℝ := fun v => M x v.val v.val
  have hu : ∀ v, f v ≤ d 0 := by
    intro v
    change M x v.val v.val ≤ d 0
    calc
      M x v.val v.val = ∑ i, d i * inner ℝ (e i) v.val ^ 2 := h v.val
      _ ≤ ∑ i, d 0 * inner ℝ (e i) v.val ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hd (Fin.zero_le i)) (sq_nonneg _)
      _ = d 0 := by
        rw [← Finset.mul_sum, hs v.val, v.property, one_pow, mul_one]
  have hb : BddAbove (Set.range f) := by
    refine ⟨d 0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hu v
  change (⨆ v, f v) = d 0
  apply le_antisymm
  · exact ciSup_le hu
  · calc
      d 0 = f v₀ := h0.symm
      _ ≤ ⨆ v, f v := le_ciSup hb v₀

end Variation

end Landau
