-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.RadialSmooth
public import Landau.PairSmooth
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem tested_smooth {u : Field n} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ 2 φ)
    (γ : ℝ) (he : 0 < ε) (i j : Idx n) (a : Fin 3) :
    ContDiff ℝ 1 (tested γ ε φ u i j a) ∧
      Integrable (fun x => Count n * along (pairDirection i j a) (tested γ ε φ u i j a) x) (πN n) := by
  have hd : ContDiff ℝ 1 (pairDirection i j a) :=
    (direction_smooth i j a).of_le (by simp)
  have hr : ContDiff ℝ 1 (fderiv ℝ (radial (n := n) φ)) := by
    apply (radial_smooth (n := n) hφ).fderiv_right
    norm_num
  have ha : ContDiff ℝ 1 (along (pairDirection i j a) (radial φ)) := by
    unfold along
    exact hr.clm_apply hd
  have hw : ContDiff ℝ 1 (softCoeff γ ε i j) :=
    (coeff_smooth γ he i j).1.of_le (by simp)
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by simp)
  have ht : ContDiff ℝ 1 (tested γ ε φ u i j a) := by
    unfold tested
    exact ((hu₁.pow 2).mul hw).mul ha
  refine ⟨ht, ?_⟩
  have hdt : ContDiff ℝ 0 (fderiv ℝ (tested γ ε φ u i j a)) := by
    apply ht.fderiv_right
    simp
  have hc : Continuous (fun x =>
      Count n * along (pairDirection i j a) (tested γ ε φ u i j a) x) := by
    unfold along
    exact continuous_const.mul (hdt.continuous.clm_apply hd.continuous)
  exact memLp_one_iff_integrable.mp (shell_bounded hc 1)

end Soft

end Landau
