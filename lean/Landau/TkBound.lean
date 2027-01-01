-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem increment_le (hs : Generated Q S) (ht : 0 < h)
    (hv : MemLp v 2 (πN n)) (hh : Q v ≠ ⊤) :
    increment S h v v ≤ h * (Q v).toReal := by
  have hbound : ENNReal.ofReal (increment S h v v / h) ≤ Q v := by
    rw [hs.quadratic v hv]
    exact le_iSup (fun t : {u : ℝ // 0 < u} =>
      ENNReal.ofReal (increment S t.val v v / t.val)) ⟨h, ht⟩
  have hdiv : increment S h v v / h ≤ (Q v).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hh).mp hbound
  rw [mul_comm h]
  exact (div_le_iff₀ ht).mp hdiv

end TimeStep

end Landau
