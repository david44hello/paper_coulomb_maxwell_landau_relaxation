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

theorem lower (near : Nearby q) : lscForm (relaxedForm q) := by
  intro f g hf _ hlim
  by_contra hcon
  obtain ⟨r, hr, hrg⟩ := exists_between (not_le.mp hcon)
  have hfreq : ∃ᶠ k in atTop, relaxedForm q (f k) < r := by
    by_contra hnot
    have hev : ∀ᶠ k in atTop, r ≤ relaxedForm q (f k) :=
      (not_frequently.mp hnot).mono fun _ hk => not_lt.mp hk
    have hle : r ≤ liminf (fun k => relaxedForm q (f k)) atTop := by
      rw [liminf_eq]
      exact le_sSup hev
    exact absurd hr (not_lt.mpr hle)
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun k =>
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1))
  have hex : ∀ k : ℕ, ∃ v : Field n, ContDiff ℝ ∞ v ∧
      eLpNorm (v - g) 2 (πN n) ≤
        (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧ q v < r := by
    intro k
    have hclose : ∀ᶠ j in atTop,
        eLpNorm (f j - g) 2 (πN n) < (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
      hlim.eventually (gt_mem_nhds (hpos k))
    obtain ⟨j, hj, hjg⟩ := (hfreq.and_eventually hclose).exists
    obtain ⟨v, hv, hvf, hqv⟩ := near (f j) (hf j) r hj _ (hpos k)
    refine ⟨v, hv, ?_, hqv⟩
    have hsplit : v - g = (v - f j) + (f j - g) := (sub_add_sub_cancel v (f j) g).symm
    rw [hsplit]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hvf.le hjg.le)
  choose v hv hvg hqv using hex
  have hinv : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hsum : Tendsto (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ + (((k + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using hinv.add hinv
  have hvlim : Tendsto (fun k => eLpNorm (v k - g) 2 (πN n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) hvg
  have hup : relaxedForm q g ≤ liminf (fun k => q (v k)) atTop := by
    unfold relaxedForm
    exact iInf_le (fun u : {u : ℕ → Field n // (∀ k, ContDiff ℝ ∞ (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - g) 2 (πN n)) atTop (𝓝 0)} =>
        liminf (fun k => q (u.val k)) atTop) ⟨v, hv, hvlim⟩
  have hlow : liminf (fun k => q (v k)) atTop ≤ r :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun k => (hqv k).le).frequently
  exact absurd hrg (not_lt.mpr (hup.trans hlow))

end ClosureForm

end Landau
