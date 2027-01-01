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

theorem slope_supported {f : V → ℝ} (hf : Profile R δ a f) {v : V}
    (hv : v ∉ slab R δ a) : fderiv ℝ f v = 0 := by
  have hmin : IsLocalMin f v := by
    show ∀ᶠ w in 𝓝 v, f v ≤ f w
    exact Filter.Eventually.of_forall fun w =>
      (hf.outside v hv).le.trans (hf.range w).1
  exact hmin.fderiv_eq_zero

end Cluster

end Landau
