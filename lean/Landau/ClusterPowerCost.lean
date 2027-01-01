-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.SoftDriftContinuous
public import Landau.NormalDensity
public import Landau.ShiftExtension

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private lemma power_cross_rev (v w : V) : cross w v = -cross v w := by
  ext l
  fin_cases l
  · change w 1 * v 2 - w 2 * v 1 = -(v 1 * w 2 - v 2 * w 1)
    ring
  · change w 2 * v 0 - w 0 * v 2 = -(v 2 * w 0 - v 0 * w 2)
    ring
  · change w 0 * v 1 - w 1 * v 0 = -(v 0 * w 1 - v 1 * w 0)
    ring

private lemma power_pairQ_continuous (γ : ℝ) (he : 0 < ε)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (i j : Idx n) :
    Continuous (fun x : Gas n => pairQ γ ε φ (x i) (x j)) := by
  have hd (v : V) : pairQ γ ε φ v v = 0 := by
    have hv : cross v v = 0 := by
      ext l
      have hh := congrArg (fun z : V => z l) (power_cross_rev v v)
      change cross v v l = -(cross v v l) at hh
      change cross v v l = (0 : ℝ)
      linarith only [hh]
    simp [pairQ, hv]
  have hs (v w : V) : pairQ γ ε φ w v = pairQ γ ε φ v w := by
    unfold pairQ
    rw [power_cross_rev v w, norm_neg, norm_sub_rev w v]
    ring
  let p : Gas n → Gas 0 := fun x l => if l = 0 then x i else x j
  have hp : Continuous p := by
    apply continuous_pi
    intro l
    by_cases hl : l = 0
    · simp only [p, if_pos hl]
      exact continuous_apply i
    · simp only [p, if_neg hl]
      exact continuous_apply j
  have hpair : (fun x : Gas n => pairQ γ ε φ (x i) (x j)) =
      (fun x : Gas n => 2 * drift γ ε φ (p x)) := by
    funext x
    change _ = 2 * ((∑ a : Fin 2, ∑ b : Fin 2,
      pairQ γ ε φ (p x a) (p x b)) / (2 * Count 0 * (Count 0 - 1)))
    simp only [Fin.sum_univ_two]
    change _ = 2 * ((pairQ γ ε φ (x i) (x i) + pairQ γ ε φ (x i) (x j) +
      (pairQ γ ε φ (x j) (x i) + pairQ γ ε φ (x j) (x j))) /
        (2 * Count 0 * (Count 0 - 1)))
    rw [hd (x i), hd (x j), hs (x i) (x j)]
    norm_num [Count] <;> ring
  rw [hpair]
  exact continuous_const.mul ((Soft.drift_continuous (n := 0) γ he hφ).comp hp)

theorem shell_test_int (hu : ContDiff ℝ ∞ u) (hk : 5 ≤ k) (α : ℝ) (he : 0 < ε)
    (i j : Idx n) :
    Integrable (fun x => u x ^ 2 * changeQ α ε k (x i) (x j)) (πN n) := by
  have hk₂ : 2 ≤ k := by linarith
  have hφ : ContDiff ℝ 2 (fun s : ℝ => s ^ k) :=
    (unshifted_smooth hk₂).1
  have hq : Continuous (fun x : Gas n => changeQ α ε k (x i) (x j)) := by
    unfold changeQ
    exact power_pairQ_continuous (-2-α) he hφ i j
  have hc : Continuous (fun x : Gas n => u x ^ 2 * changeQ α ε k (x i) (x j)) :=
    (hu.continuous.pow 2).mul hq
  exact memLp_one_iff_integrable.mp (shell_bounded hc 1)

end Cluster

end Landau
