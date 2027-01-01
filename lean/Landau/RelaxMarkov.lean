-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

/-- Apply the contraction to every approximating sequence before taking the infimum. -/
theorem smooth_markov (pre : PreEnergy q) : SmoothMarkov (relaxedForm q) := by
  intro f _ T hT hz hLip hmem
  unfold relaxedForm
  refine le_iInf fun u => ?_
  let v : ℕ → Field n := fun k => T ∘ u.val k
  have hv : ∀ k, ContDiff ℝ ∞ (v k) := fun k => hT.comp (u.property.1 k)
  have hlim : Tendsto (fun k => eLpNorm (v k - T ∘ f) 2 (πN n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      u.property.2 (fun _ => by simp) fun k => ?_
    apply eLpNorm_mono_ae
    · exact (hv k).continuous.aestronglyMeasurable.sub hmem.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      simpa only [Pi.sub_apply, v, Function.comp_apply, ← dist_eq_norm,
        NNReal.coe_one, one_mul] using hLip.dist_le_mul (u.val k x) (f x)
  refine iInf_le_of_le ⟨v, hv, hlim⟩ ?_
  exact liminf_le_liminf (Eventually.of_forall fun k =>
    pre.markov (u.val k) (u.property.1 k) T hT hz hLip)

end ClosureForm

end Landau
