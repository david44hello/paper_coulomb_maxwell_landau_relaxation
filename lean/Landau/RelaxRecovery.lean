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

theorem recovery (near : Nearby q) : Recovery q := by
  intro f hf hfin
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun k =>
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1))
  have heps : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k : ℕ => ((k : ℝ≥0∞))⁻¹) 1).mpr
      ENNReal.tendsto_inv_nat_nhds_zero
  have hex : ∀ k : ℕ, ∃ v : Field n, ContDiff ℝ ∞ v ∧
      eLpNorm (v - f) 2 (πN n) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧
      q v < relaxedForm q f + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun k =>
    near f hf _ (ENNReal.lt_add_right hfin (hpos k).ne') _ (hpos k)
  have hch : ∃ u : ℕ → Field n, ∀ k, ContDiff ℝ ∞ (u k) ∧
      eLpNorm (u k - f) 2 (πN n) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧
      q (u k) < relaxedForm q f + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
    ⟨fun k => Classical.choose (hex k), fun k => Classical.choose_spec (hex k)⟩
  obtain ⟨u, hu⟩ := hch
  have hsmooth : ∀ k, ContDiff ℝ ∞ (u k) := fun k => (hu k).1
  have hnear : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heps
      (fun k => by simp) (fun k => (hu k).2.1.le)
  have hlow : relaxedForm q f ≤ liminf (fun k => q (u k)) atTop := by
    unfold relaxedForm
    exact iInf_le_of_le ⟨u, hsmooth, hnear⟩ le_rfl
  have hbound : Tendsto (fun k : ℕ => relaxedForm q f + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹)
      atTop (𝓝 (relaxedForm q f)) := by
    have hsum := heps.const_add (relaxedForm q f)
    rwa [add_zero] at hsum
  have hhigh : limsup (fun k => q (u k)) atTop ≤ relaxedForm q f :=
    (limsup_le_limsup (Eventually.of_forall fun k => (hu k).2.2.le)).trans_eq
      hbound.limsup_eq
  exact ⟨u, hsmooth, hnear, tendsto_of_le_liminf_of_limsup_le hlow hhigh⟩

end ClosureForm

end Landau
