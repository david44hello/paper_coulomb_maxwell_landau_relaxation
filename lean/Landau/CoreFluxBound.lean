-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma core_weight_lower (γ : ℝ) {ε : ℝ} (he : 0 < ε) (i j : Idx n) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Gas n, energy x = 3 * Count n →
      ENNReal.ofReal c ≤ (ENNReal.ofReal (‖x i - x j‖ ^ 2 + ε)) ^ (γ / 2) := by
  have hN := count_pos n
  have hM : 0 < 6 * Count n + ε := by positivity
  refine ⟨min (ε ^ (γ / 2)) ((6 * Count n + ε) ^ (γ / 2)),
    lt_min (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos hM _), ?_⟩
  intro x hx
  have hlo : ε ≤ ‖x i - x j‖ ^ 2 + ε :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hhi : ‖x i - x j‖ ^ 2 + ε ≤ 6 * Count n + ε :=
    add_le_add_left (diameter_sq hx i j) ε
  have hp : 0 < ‖x i - x j‖ ^ 2 + ε := he.trans_le hlo
  calc
    _ ≤ ENNReal.ofReal
        (((ENNReal.ofReal (‖x i - x j‖ ^ 2 + ε)) ^ (γ / 2)).toReal) := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total 0 (γ / 2) with hγ | hγ
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow he.le hlo hγ)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hp hhi hγ)
    _ ≤ _ := by apply ENNReal.ofReal_toReal_le

private lemma core_eLpNorm_sq (g : Gas n → V) (hg : Continuous g) :
    eLpNorm g 2 (πN n) ^ 2 =
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂πN n := by
  have hform : eLpNorm g 2 (πN n) =
      (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂πN n) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm'] <;>
      first | exact hg.aestronglyMeasurable | simp [eLpNorm']
  have hs (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hv (v : V) : ENNReal.ofReal ‖v‖ = ‖v‖ₑ := by
    first
    | exact ENNReal.ofReal_coe_nnreal ‖v‖₊
    | simp
  rw [hform, hs]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), hv, ← ENNReal.rpow_natCast]
  norm_num

private def core_pair_term (γ ε : ℝ) (g : Flux n) (i j : Idx n) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal (‖x i - x j‖ ^ 2 + ε)) ^ (γ / 2) *
    ENNReal.ofReal (‖g i j x‖ ^ 2) ∂πN n

private lemma core_pair_bound (γ ε c : ℝ) (i j : Idx n)
    (hc : ∀ x : Gas n, energy x = 3 * Count n →
      ENNReal.ofReal c ≤ (ENNReal.ofReal (‖x i - x j‖ ^ 2 + ε)) ^ (γ / 2))
    (u : Field n) (hu : ContDiff ℝ ∞ u) :
    ENNReal.ofReal c * eLpNorm (rotation u i j) 2 (πN n) ^ 2 ≤
      core_pair_term γ ε (rotation u) i j := by
  have hr := rotation_cont hu i j
  have hsq : Continuous (fun x => ‖rotation u i j x‖ ^ 2) := by
    have hp : Continuous (fun t : ℝ => t ^ (2 : ℕ)) := by fun_prop
    exact hp.comp hr.norm
  have hm : Measurable (fun x => ENNReal.ofReal (‖rotation u i j x‖ ^ 2)) :=
    hsq.measurable.ennreal_ofReal
  rw [core_eLpNorm_sq _ hr, ← lintegral_const_mul _ hm]
  unfold core_pair_term
  apply lintegral_mono_ae
  filter_upwards [gas_shell n] with x hx
  exact mul_le_mul_of_nonneg_right (hc x hx.1) bot_le

private lemma core_single_le_sum (F : Idx n → Idx n → ℝ≥0∞) (i j : Idx n) :
    F i j ≤ ∑ a, ∑ b, F a b := by
  calc
    F i j ≤ ∑ b, F i b :=
      Finset.single_le_sum (f := F i) (fun _ _ => bot_le) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, F a b :=
      Finset.single_le_sum (f := fun a => ∑ b, F a b)
        (fun _ _ => bot_le) (Finset.mem_univ i)

private lemma core_unscale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {s t : ℝ≥0∞} (h : ENNReal.ofReal c * s ≤ t) :
    s ≤ ENNReal.ofReal ((a * (b * c))⁻¹) *
      (ENNReal.ofReal a * (ENNReal.ofReal b * t)) := by
  let d := a * (b * c)
  have hd : 0 < d := mul_pos ha (mul_pos hb hc)
  have hcancel : ENNReal.ofReal (d⁻¹) * ENNReal.ofReal d = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hd).le,
      inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one]
  calc
    s = ENNReal.ofReal (d⁻¹) * (ENNReal.ofReal d * s) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      dsimp only [d]
      rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hb.le,
        mul_assoc, mul_assoc (ENNReal.ofReal b)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h bot_le) bot_le

theorem rotation_estimate (γ : ℝ) {ε : ℝ} (he : 0 < ε) (i j : Idx n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Field n, ContDiff ℝ ∞ u →
      eLpNorm (rotation u i j) 2 (πN n) ^ 2 ≤ C * ClosureForm.pure γ ε u := by
  obtain ⟨c, hc, hw⟩ := core_weight_lower γ he i j
  let a := Count n / 4
  let b := 2 / (Count n * (Count n - 1))
  have hN := count_pos n
  have hNm : 0 < Count n - 1 := by
    apply sub_pos.mpr
    unfold Count
    exact_mod_cast (show 1 < n + 2 by omega)
  have ha : 0 < a := div_pos hN (by norm_num)
  have hb : 0 < b := div_pos (by norm_num) (mul_pos hN hNm)
  refine ⟨ENNReal.ofReal ((a * (b * c))⁻¹), ENNReal.ofReal_ne_top, ?_⟩
  intro u hu
  have hp := core_pair_bound γ ε c i j hw u hu
  have hsum := hp.trans (core_single_le_sum (core_pair_term γ ε (rotation u)) i j)
  simpa only [ClosureForm.pure, ellipticCore, regularCost, ENNReal.ofReal_zero,
    zero_mul, add_zero, core_pair_term, a, b] using core_unscale ha hb hc hsum

end ClosureForm

end Landau
