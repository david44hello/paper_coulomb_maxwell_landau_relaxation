-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

open MeasureTheory.Measure in
private lemma raw_nonneg_ae {n : ℕ} {f : V → ℝ} (hf : Normalized f) :
    ∀ᵐ x ∂Measure.pi (fun _ : Idx n => (volume : Measure V)), 0 ≤ raw f x := by
  let μ : Idx n → Measure V := fun _ => volume
  have hcoord : ∀ᵐ x ∂Measure.pi μ, ∀ i : Idx n, 0 ≤ f (x i) := by
    refine ae_all_iff.mpr fun i => ?_
    have hev : QuasiMeasurePreserving (fun x : Gas n => x i)
        (Measure.pi μ) (μ i) := by
      apply quasiMeasurePreserving_eval
    exact hev.ae hf.density.nonneg
  filter_upwards [hcoord] with x hx
  exact Finset.prod_nonneg fun i _ => hx i

private lemma raw_mass_one {n : ℕ} {f : V → ℝ} (hf : Normalized f) :
    (∫ x, raw f x ∂Measure.pi (fun _ : Idx n => (volume : Measure V))) = 1 := by
  let μ : Idx n → Measure V := fun _ => volume
  calc
    (∫ x, raw f x ∂Measure.pi μ) = ∏ i : Idx n, ∫ v, f v ∂μ i := by
      unfold raw
      apply integral_fintype_prod_eq_prod (μ := μ) (f := fun _ : Idx n => f)
      all_goals exact fun _ => density_integrable hf.density
    _ = 1 := by simp [μ, hf.density.mass]

theorem raw_integrable {n : ℕ} {f : V → ℝ} (hf : Normalized f) :
    Integrable (raw (n := n) f) (Measure.pi (fun _ : Idx n => (volume : Measure V))) ∧
    (∫ x, raw f x ∂Measure.pi (fun _ : Idx n => (volume : Measure V))) = 1 ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Idx n => (volume : Measure V)), 0 ≤ raw f x) := by
  have hm := raw_mass_one (n := n) hf
  refine ⟨?_, hm, raw_nonneg_ae hf⟩
  by_contra h
  exact one_ne_zero (hm.symm.trans (integral_undef h))

end Landau
