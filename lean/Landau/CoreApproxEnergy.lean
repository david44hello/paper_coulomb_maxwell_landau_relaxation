-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage
public import Landau.RegularRecovery

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

theorem core_identify (γ : ℝ) {ε : ℝ} (he : 0 < ε) {f : Field n}
    {g : Flux n} (hg : InGraph f g)
    (hG : g = rotation f) : regularForm γ ε f = ClosureForm.pure γ ε f := by
  subst g
  rw [regular_unique hg (fun _ hg' => unique_rotation hg hg') γ ε]
  simp only [ClosureForm.pure, ellipticCore, ENNReal.ofReal_zero, zero_mul, add_zero]

end ClosureForm

end Landau
