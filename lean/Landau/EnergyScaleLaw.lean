-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DirichletEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace EnergyProof
variable {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞}

theorem scale (th : MarkovTheory) (hs : Generated Q S)
    (f : Field n) (hf : MemLp f 2 (πN n)) (a : ℝ) :
    Q (a • f) = ENNReal.ofReal (a^2) * Q f := by
  clear th
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hfi : Integrable f (πN n) := hf.integrable (by norm_num)
  have haf : MemLp (a • f) 2 (πN n) := hf.const_smul a
  have hinc (t : ℝ) (ht : 0 < t) :
      (∫ x, ((a • f) x - S t (a • f) x) * (a • f) x ∂πN n) =
        a^2 * (∫ x, (f x - S t f x) * f x ∂πN n) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs.scale t ht.le a f hfi] with x hx
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hs.quadratic (a • f) haf, hs.quadratic f hf, ENNReal.mul_iSup]
  apply iSup_congr
  intro t
  rw [hinc t.val t.property, mul_div_assoc, ENNReal.ofReal_mul (sq_nonneg a)]

end EnergyProof

end Landau
