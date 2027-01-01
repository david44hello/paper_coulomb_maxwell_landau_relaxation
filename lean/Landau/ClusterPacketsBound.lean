-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterTransfer
public import Landau.ClusterMassTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem packet_slab_control (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (i : ↥A) {C : ℝ} (hC : 0 < C)
    (hball : volume.real (Metric.ball (pole R) (3*δ)) ≤ C*(3*δ)^3) :
    (∫ x, residue A f i.val x * onSlab R δ a (x i.val) ∂πN n) ≤
      exp 100 * C * 27 / a * normMass (packet A f) := by
  have hδ : 0 < δ := h.thin
  have ha : 0 < a := h.bounds.2.1
  have hd : 0 ≤ C * (3 * δ)^3 := by positivity
  have hres := integrate_residue hp h hA hf i hd (slab_test h i hball)
  have hcoef : exp 100 * (C * (3 * δ)^3) / (a * δ^3) =
      exp 100 * C * 27 / a := by
    field_simp <;> ring
  rw [hcoef] at hres
  exact hres

end Cluster

end Landau
