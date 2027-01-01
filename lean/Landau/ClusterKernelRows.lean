-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterLinTest
public import Landau.ClusterJointBorel
public import Landau.ClusterCoordinates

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

theorem kernel_rows (r : Frame A m) (hf : Profile R δ a f)
    (i : ↥A) {D : ℝ} {t : Data A → ℝ} (ht : admissibleTest R δ a D i t)
    (y : Data A) (hs : IsCompact (slab R δ a)) :
    Integrable (fun v => t (Function.update y i v)) volume ∧
    Integrable (fun v => kernelTest m f i t (Function.update y i v)) volume ∧
    Integrable (fun v => weightedData m f (Function.update y i v)) volume := by
  have hu : Measurable (fun v : V => Function.update y i v) := by
    apply Measurable.of_eval
    intro j
    change Measurable (fun v : V => Function.update y i v j)
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact measurable_id
    · simpa only [Function.update_of_ne h] using
        (measurable_const : Measurable (fun _ : V => y j))
  obtain ⟨C, hC⟩ := ht.2.1
  obtain ⟨hjm, hjb, hwm, hwb, _⟩ := joint_data hf i
  let B : ℝ := exp (Peel.base (Count n) (Count m) (3 * A.card))
  have href : ∀ z : Data A, reference m z ∈ Icc (0 : ℝ) B :=
    fun z => ⟨reference_nonneg m z, ref_upper r z⟩
  have hmul {x X z W : ℝ} (hx : x ∈ Icc (0 : ℝ) X)
      (hz : z ∈ Icc (0 : ℝ) W) : x * z ∈ Icc (0 : ℝ) (X * W) :=
    ⟨mul_nonneg hx.1 hz.1, mul_le_mul hx.2 hz.2 hz.1 (hx.1.trans hx.2)⟩
  have ht0 : ∀ v : V, v ∉ slab R δ a → t (Function.update y i v) = 0 := by
    intro v hv
    apply ht.2.2.1
    simpa only [Function.update_self] using hv
  have hkm : Measurable (kernelTest m f i t) := by
    unfold kernelTest
    exact ((ref_meas m A).mul hwm).mul ht.1
  have hdm : Measurable (weightedData (A := A) m f) := by
    unfold weightedData
    exact (ref_meas m A).mul hjm
  refine ⟨?_, ?_, ?_⟩
  · refine kernel_image_integrable (C := C) hs
      (fun v : V => t (Function.update y i v)) (ht.1.comp hu) ?_ ht0
    intro v
    exact hC (Function.update y i v)
  · refine kernel_image_integrable (C := B * 1 * C) hs
      (fun v : V => kernelTest m f i t (Function.update y i v))
      (hkm.comp hu) ?_ ?_
    · intro v
      exact hmul (hmul (href (Function.update y i v))
        (hwb (Function.update y i v))) (hC (Function.update y i v))
    · intro v hv
      simp only [kernelTest, ht0 v hv, mul_zero]
  · refine kernel_image_integrable (C := B * 1) hs
      (fun v : V => weightedData m f (Function.update y i v))
      (hdm.comp hu) ?_ ?_
    · intro v
      exact hmul (href (Function.update y i v)) (hjb (Function.update y i v))
    · intro v hv
      simp [weightedData, (update_joint f i y v).1, hf.outside v hv]

end Cluster

end Landau
