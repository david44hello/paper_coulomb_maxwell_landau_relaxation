-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterBox
public import Landau.ClusterFubini
public import Landau.ClusterJointDist
public import Landau.ClusterKernelInt
public import Landau.ClusterKernelRows
public import Landau.ClusterOnSlab
public import Landau.ClusterReplace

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

theorem replacement (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) : uniformBound R δ a f r := by
  intro i t D hd ht
  obtain ⟨hbox,hvol⟩ := box_volume h
  obtain ⟨hZ,hm⟩ := projected_mass hp hf hA
  have hint := (kernel_integral hp hf i ht).1
  have hpos : 0 < a*δ^3 := mul_pos h.bounds.2.1 (pow_pos h.thin _)
  let c := exp 100 * D / (a*δ^3)
  rw [hm,← integral_const_mul]
  apply replace_coordinate i hint (hZ.const_mul c)
  intro y
  obtain ⟨h1,h2,h3⟩ := kernel_rows r hf i ht y (slab_compact ..)
  rw [integral_const_mul]
  exact kernel_replace r hf ht y (update_joint f i y) h1 h2 h3 hbox hpos hvol
    (possible_distortion h hA r hf i y) hd

theorem integrate_residue (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (i : ↥A) {t : Data A → ℝ} {D : ℝ}
    (hd : 0 ≤ D) (ht : admissibleTest R δ a D i t) :
    (∫ x, residue A f i.val x * t (readout A x) ∂πN n) ≤
      exp 100 * D / (a*δ^3) * normMass (packet A f) := by
  rw [(kernel_integral hp hf i ht).2]
  exact replacement hp h hA hf i t D hd ht

end Cluster

end Landau
