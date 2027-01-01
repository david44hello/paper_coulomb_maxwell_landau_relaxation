-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

theorem stats_expansion (v : Gas n) :
    (sampleStats v).1 = mean (fun z => z) v ∧
    (sampleStats v).2 = (mean (fun z => ‖z‖^2) v - ‖mean (fun z => z) v‖^2) / 3 := by
  refine ⟨rfl, ?_⟩
  let m : V := mean (fun z => z) v
  have hc : Count n ≠ 0 := by
    unfold Count
    positivity
  have hsum : (∑ i, v i) = Count n • m := by
    change (∑ i, v i) = Count n • ((Count n)⁻¹ • ∑ i, v i)
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hinner : (∑ i, inner ℝ (v i) m) = Count n * ‖m‖ ^ 2 := by
    rw [← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hconst : (∑ _i : Idx n, ‖m‖ ^ 2) = Count n * ‖m‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Idx, Fintype.card_fin,
      nsmul_eq_mul, Count]
  change (∑ i, ‖v i - m‖ ^ 2) / (3 * Count n) =
    ((Count n)⁻¹ * (∑ i, ‖v i‖ ^ 2) - ‖m‖ ^ 2) / 3
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hinner, hconst]
  field_simp [hc] <;> ring

end Sample

end Landau
