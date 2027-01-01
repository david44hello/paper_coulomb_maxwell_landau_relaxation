-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem profile_density {n : ℕ} {f : V → ℝ} (hf : Normalized f)
    {z : Parameters} (hp : ∀ᵐ x ∂πN n, 0 ≤ profile f z x) (hz : 0 < total n f z) :
    Density (πN n) (unitSlice n f z) ∧ Symmetric (πN n) (unitSlice n f z) := by
  have hm : ∀ s : Finset (Idx n),
      Measurable (fun x : Gas n => ∏ i ∈ s, f (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have he : Measurable (fun x : Gas n => x i) := measurable_pi_apply i
      exact (hf.density.meas.comp he).mul ih
  have hprof : Measurable (profile (n := n) f z) :=
    (hm Finset.univ).comp (measurable_affine (n := n) z)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact hprof.div (show Measurable (fun _ : Gas n => total n f z) from measurable_const)
  · exact hp.mono fun _ hx => div_nonneg hx hz.le
  · change (∫ x : Gas n, profile f z x / total n f z ∂πN n) = 1
    rw [integral_div]
    exact div_self hz.ne'
  · intro e
    apply Filter.Eventually.of_forall
    intro v
    have he : profile f z (v ∘ e) = profile f z v := by
      exact Equiv.prod_comp e (fun i => f (affineTest z v i))
    exact congrArg (fun a : ℝ => a / total n f z) he

end Landau
