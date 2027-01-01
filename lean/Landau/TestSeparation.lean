-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem test_separate {n : ℕ} (f : Field n) (hf : MemLp f 2 (πN n))
    (ht : ∀ v : Field n, ContDiff ℝ ∞ v → (∫ x, f x * v x ∂πN n) = 0) :
    f =ᵐ[πN n] 0 := by
  letI := gas_probability n
  have hi : Integrable f (πN n) := hf.integrable (by norm_num)
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · exact hi.locallyIntegrable
  · intro v hv hc
    simpa [smul_eq_mul, mul_comm] using ht v hv

end Landau
