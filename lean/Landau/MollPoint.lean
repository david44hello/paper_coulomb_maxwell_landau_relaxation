-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma outer_tendsto (n : ℕ) :
    Tendsto (fun k : ℕ => (bump n k).rOut) atTop (𝓝 0) := by
  have shift : Tendsto (fun k : ℕ => (k:ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have quotient : Tendsto (fun k : ℕ => (2:ℝ) / ((k:ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop shift
  exact quotient

private lemma outer_le (n k : ℕ) :
    (bump n k).rOut ≤ 2 * (bump n k).rIn := by
  change (2:ℝ) / ((k:ℝ) + 2) ≤ 2 * (1 / ((k:ℝ) + 2))
  exact le_of_eq (by ring)

theorem ae_approx {f : Gas n → E} (hf : Integrable f (flatVol n)) :
    ∀ᵐ x ∂flatVol n, Tendsto (fun k => avg k f x) atTop (𝓝 (f x)) := by
  have key := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := flatVol n) (g := f) (φ := fun k : ℕ => bump n k) (l := atTop) (K := 2)
    (outer_tendsto n) (Eventually.of_forall fun k => outer_le n k)
    hf.locallyIntegrable
  filter_upwards [key] with x hx
  exact hx

end Mollify

end Landau
