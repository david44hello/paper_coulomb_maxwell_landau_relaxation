-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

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

theorem compare_average (hp : Polar r ν) (w : Data A → ℝ) (g : Field n) (C : ℝ)
    (hw : Measurable w) (hwi : Integrable (fun x => w (readout A x)) (πN n))
    (hg : Measurable g) (hi : Integrable (fun x => w (readout A x) * g x) (πN n))
    (hb : ∀ y, w y * avg r g y ≤ C * w y) :
    (∫ x, w (readout A x) * g x ∂πN n) ≤ C * ∫ x, w (readout A x) ∂πN n := by
  letI := gas_probability m
  have hwm : Measurable (fun x : Gas n => w (readout A x)) :=
    hw.comp (readout_meas A)
  obtain ⟨hi₁, he₁⟩ := hp.formula (fun x => w (readout A x) * g x)
    (hwm.mul hg) hi
  obtain ⟨hi₂, he₂⟩ := hp.formula (fun x => w (readout A x)) hwm hwi
  rw [he₁, he₂, ← integral_const_mul]
  apply integral_mono hi₁ (hi₂.const_mul C)
  intro y
  change avg r (fun x => w (readout A x) * g x) y ≤
    C * avg r (fun x => w (readout A x)) y
  simpa [avg, r.read_fill, integral_const_mul] using hb y

end Cluster

end Landau
