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

private lemma raw_maxwellian_eq (x : Gas n) :
    raw maxwellian x =
      ((2 * π) ^ (-(3 / 2 : ℝ))) ^ (n + 2) * exp (-(energy x / 2)) := by
  unfold raw maxwellian energy
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_div]

private lemma affine_energy_eq (u : V) {T : ℝ} (hT : 0 < T)
    {x : Gas n} (hx : x ∈ shell n) :
    energy (affine u T x) = Count n * ‖u‖ ^ 2 + 3 * Count n * T := by
  have hs : (∑ i, x i) = 0 := hx.2
  have hinner : (∑ i, inner ℝ u (√T • x i)) = 0 := by
    rw [← inner_sum, ← Finset.smul_sum, hs, smul_zero, inner_zero_right]
  have hnorm : (∑ i, ‖√T • x i‖ ^ 2) = 3 * Count n * T := by
    simpa only [affine, add_sub_cancel_left] using (affine_shell u hT hx).2
  have hconst : (∑ _i : Idx n, ‖u‖ ^ 2) = Count n * ‖u‖ ^ 2 := by
    simp [Idx, Count, nsmul_eq_mul]
  simp only [energy, affine, norm_add_sq_real, Finset.sum_add_distrib,
    ← Finset.mul_sum, hinner, hnorm, hconst, mul_zero, add_zero]

theorem polar_density (n : ℕ) :
    ∃ ρ : Parameters → ℝ≥0∞, Measurable ρ ∧
      ∀ z : Parameters, 0 < z.2 → ∀ x ∈ shell n,
        ENNReal.ofReal (raw maxwellian (affineTest z x)) = ρ z := by
  refine ⟨fun z => ENNReal.ofReal
    (((2 * π) ^ (-(3 / 2 : ℝ))) ^ (n + 2) *
      exp (-((Count n * ‖z.1‖ ^ 2 + 3 * Count n * z.2) / 2))), ?_, ?_⟩
  · fun_prop
  · intro z hz x hx
    rw [affineTest, raw_maxwellian_eq, affine_energy_eq z.1 hz hx]

end Sample

end Landau
