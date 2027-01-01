-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.PeelVariance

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

def confined (R δ a : ℝ) (y : Data A) := ∀ i, y i ∈ slab R δ a

def joint (f : V → ℝ) (y : Data A) := ∏ i, f (y i) ^ 2

def without (f : V → ℝ) (i : ↥A) (y : Data A) :=
  ∏ j ∈ Finset.univ.erase i, f (y j) ^ 2

def weightedData (m : ℕ) (f : V → ℝ) (y : Data A) :=
  reference m y * joint f y

def kernelTest (m : ℕ) (f : V → ℝ) (i : ↥A) (t : Data A → ℝ) (y : Data A) :=
  reference m y * without f i y * t y

def onSlab (R δ a : ℝ) (v : V) :=
  (slab R δ a).indicator (fun _ => (1:ℝ)) v

def innerKernel (α ε : ℝ) (R δ a : ℝ) (i j : ↥A) (y : Data A) :=
  onSlab R δ a (y i) * singular α ε (y i) (y j)

def closeKernel (α ε : ℝ) (R δ a t : ℝ) (i j : ↥A) (y : Data A) :=
  (Metric.ball (y j) t).indicator
    (fun v => onSlab R δ a v * singular α ε v (y j)) (y i)

def admissibleTest (R δ a D : ℝ) (i : ↥A) (t : Data A → ℝ) : Prop :=
  Measurable t ∧ (∃ C, ∀ y, t y ∈ Icc (0:ℝ) C) ∧
  (∀ y, y i ∉ slab R δ a → t y = 0) ∧
  ∀ y, (∫ v, t (Function.update y i v)) ≤ D

def uniformBound (R δ a : ℝ) (f : V → ℝ) (r : Frame A m) : Prop :=
  ∀ i : ↥A, ∀ t : Data A → ℝ, ∀ D : ℝ, 0 ≤ D → admissibleTest R δ a D i t →
    (∫ y, kernelTest m f i t y) ≤ exp 100 * D / (a*δ^3) * normMass (packet A f)

def ordinaryMoment (k : ℝ) (n : ℕ) :=
  (∫ x : Gas n, ‖x 0‖^(2*k) ∂πN n)

end Cluster

end Landau
