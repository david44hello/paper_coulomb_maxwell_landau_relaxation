-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.RadialDom

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma drift_cross_sq_continuous (i j : Idx n) :
    Continuous (fun x : Gas n => ‖cross (x i) (x j)‖ ^ 2) := by
  have hx (r : Idx n) : Continuous (fun x : Gas n => x r) :=
    continuous_apply r
  have hc (r : Idx n) (a : Fin 3) :
      Continuous (fun x : Gas n => x r a) :=
    (EuclideanSpace.proj a : V →L[ℝ] ℝ).continuous.comp (hx r)
  have ht (a b : Fin 3) :
      Continuous (fun x : Gas n => x i a * x j b - x i b * x j a) :=
    ((hc i a).mul (hc j b)).sub ((hc i b).mul (hc j a))
  simp_rw [EuclideanSpace.norm_sq_eq]
  apply continuous_finsetSum
  intro a _
  fin_cases a
  · exact (ht 1 2).norm.pow 2
  · exact (ht 2 0).norm.pow 2
  · exact (ht 0 1).norm.pow 2

private lemma drift_pairQ_continuous (γ : ℝ) (he : 0 < ε)
    (hφ : ContDiff ℝ 2 φ) (i j : Idx n) :
    Continuous (fun x : Gas n => pairQ γ ε φ (x i) (x j)) := by
  have hd : ContDiff ℝ 1 (deriv φ) := by
    have h : ContDiff ℝ (1 + 1) φ := hφ.of_le (by norm_num)
    rw [contDiff_succ_iff_deriv] at h
    tauto
  have hdd : ContDiff ℝ 0 (deriv (deriv φ)) := by
    have h : ContDiff ℝ (0 + 1) (deriv φ) := hd.of_le (by simp)
    rw [contDiff_succ_iff_deriv] at h
    tauto
  have hx (r : Idx n) : Continuous (fun x : Gas n => x r) :=
    continuous_apply r
  have hs (r : Idx n) : Continuous (fun x : Gas n => ‖x r‖ ^ 2) :=
    (hx r).norm.pow 2
  have hd₁ (r : Idx n) :
      Continuous (fun x : Gas n => deriv φ (‖x r‖ ^ 2)) :=
    hd.continuous.comp (hs r)
  have hd₂ (r : Idx n) :
      Continuous (fun x : Gas n => deriv (deriv φ) (‖x r‖ ^ 2)) :=
    hdd.continuous.comp (hs r)
  have hb : Continuous (fun x : Gas n => ‖x i - x j‖ ^ 2 + ε) :=
    (((hx i).sub (hx j)).norm.pow 2).add continuous_const
  have hp : Continuous (fun x : Gas n => (‖x i - x j‖ ^ 2 + ε) ^ (γ / 2)) := by
    apply hb.rpow_const
    intro x
    exact Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) he))
  unfold pairQ
  apply Continuous.mul
  · exact continuous_const.mul hp
  · exact (((hd₂ i).add (hd₂ j)).mul (drift_cross_sq_continuous i j)).sub
      (((hd₁ i).sub (hd₁ j)).mul ((hs i).sub (hs j)))

theorem drift_continuous (γ : ℝ) (he : 0 < ε) (hφ : ContDiff ℝ 2 φ) :
    Continuous (drift (n := n) γ ε φ) := by
  unfold drift
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact drift_pairQ_continuous γ he hφ i j

end Soft

end Landau
