-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.CoeffSmooth
public import Landau.MarkDReal

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma rate_sum_real {ι : Type*} [Fintype ι]
    {f : ι → ℝ} {g : ι → ℝ≥0∞}
    (h : ∀ i, 0 ≤ f i ∧ g i = ENNReal.ofReal (f i)) :
    0 ≤ (∑ i, f i) ∧ (∑ i, g i) = ENNReal.ofReal (∑ i, f i) := by
  refine ⟨Finset.sum_nonneg (fun i _ => (h i).1), ?_⟩
  calc
    (∑ i, g i) = ∑ i, ENNReal.ofReal (f i) :=
      Finset.sum_congr rfl (fun i _ => (h i).2)
    _ = ENNReal.ofReal (∑ i, f i) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      exact fun i _ => (h i).1

private lemma rate_pair_real {u : Field n} (hu : ContDiff ℝ ∞ u)
    (γ : ℝ) (he : 0 < ε) (i j : Idx n) :
    0 ≤ (∫ x, softCoeff γ ε i j x * ‖rotation u i j x‖^2 ∂πN n) ∧
    (∫⁻ x, (ENNReal.ofReal (‖x i - x j‖^2 + ε)) ^ (γ / 2) *
      ENNReal.ofReal (‖rotation u i j x‖^2) ∂πN n) =
      ENNReal.ofReal (∫ x, softCoeff γ ε i j x *
        ‖rotation u i j x‖^2 ∂πN n) := by
  have hc := coeff_smooth γ he i j
  have hcont : Continuous (fun x : Gas n =>
      softCoeff γ ε i j x * ‖rotation u i j x‖^2) := by
    simp only [sq]
    exact hc.1.continuous.mul
      ((rotation_cont hu i j).norm.mul (rotation_cont hu i j).norm)
  have hi : Integrable (fun x : Gas n =>
      softCoeff γ ε i j x * ‖rotation u i j x‖^2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hcont 1)
  have h0 : ∀ x : Gas n, 0 ≤ softCoeff γ ε i j x *
      ‖rotation u i j x‖^2 :=
    fun x => mul_nonneg (hc.2 x).le (sq_nonneg _)
  refine ⟨integral_nonneg h0, ?_⟩
  symm
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0)]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hw : ENNReal.ofReal (softCoeff γ ε i j x) =
      (ENNReal.ofReal (‖x i - x j‖^2 + ε)) ^ (γ / 2) := by
    unfold softCoeff
    symm
    apply ENNReal.ofReal_rpow_of_pos
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) he
  change ENNReal.ofReal (softCoeff γ ε i j x * ‖rotation u i j x‖^2) =
    (ENNReal.ofReal (‖x i - x j‖^2 + ε)) ^ (γ / 2) *
      ENNReal.ofReal (‖rotation u i j x‖^2)
  rw [ENNReal.ofReal_mul (hc.2 x).le, hw]

theorem smooth_rate_real {u : Field n} (hu : ContDiff ℝ ∞ u) (γ : ℝ) (he : 0 < ε) :
    let r := ∑ i, ∑ j, ∫ x, softCoeff γ ε i j x * ‖rotation u i j x‖^2 ∂πN n
    0 ≤ r ∧ regularCost γ ε (rotation u) =
      ENNReal.ofReal (2 / (Count n * (Count n-1)) * r) := by
  have h := rate_sum_real (fun i : Idx n =>
    rate_sum_real (fun j : Idx n => rate_pair_real hu γ he i j))
  have hn : 1 < Count n := by
    unfold Count
    exact_mod_cast (show 1 < n + 2 by omega)
  have hfac : 0 ≤ 2 / (Count n * (Count n - 1)) :=
    div_nonneg (by norm_num)
      (mul_nonneg (le_trans zero_le_one hn.le) (sub_nonneg.mpr hn.le))
  dsimp only
  refine ⟨h.1, ?_⟩
  unfold regularCost
  rw [h.2, ENNReal.ofReal_mul hfac]

end Soft

end Landau
