-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem graph_ae {n : ℕ} {u v : Field n} {g : Flux n}
    (he : u =ᵐ[πN n] v) (h : InGraph u g) : InGraph v g := by
  rcases h with ⟨hu, hg, a, ha, hlim, hrot⟩
  refine ⟨hu.ae_eq he, hg, a, ha, ?_, hrot⟩
  apply hlim.congr'
  filter_upwards with k
  apply eLpNorm_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun t : ℝ => a k x - t) hx

end Landau
