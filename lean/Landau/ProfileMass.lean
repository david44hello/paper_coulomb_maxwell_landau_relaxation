-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem profile_mass {n : ℕ} {f : V → ℝ} {z : Parameters}
    (hp : ∀ᵐ x ∂πN n, 0 ≤ profile f z x) (hi : Integrable (profile f z) (πN n))
    (hz : 0 < total n f z) {A : Set (Gas n)} :
    (∫⁻ x in A, ENNReal.ofReal (profile f z x) ∂πN n) =
      ENNReal.ofReal (total n f z) * ENNReal.ofReal (testMass (unitSlice n f z) A) := by
  have hiA : Integrable (profile f z) ((πN n).restrict A) := hi.restrict
  have hpA : ∀ᵐ x ∂(πN n).restrict A, 0 ≤ profile f z x :=
    ae_restrict_of_ae hp
  have hmul : ∀ x : Gas n, total n f z * unitSlice n f z x = profile f z x := by
    intro x
    unfold unitSlice
    rw [mul_comm, div_mul_cancel₀ _ hz.ne']
  rw [← ENNReal.ofReal_mul hz.le, testMass, ← integral_const_mul]
  simp only [hmul]
  exact (ofReal_integral_eq_lintegral_ofReal hiA hpA).symm

end Landau
