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

private lemma q_cross_flip (v w : V) :
    cross v w = -cross w v := by
  ext l
  fin_cases l
  · change v 1 * w 2 - v 2 * w 1 = -(w 1 * v 2 - w 2 * v 1)
    ring
  · change v 2 * w 0 - v 0 * w 2 = -(w 2 * v 0 - w 0 * v 2)
    ring
  · change v 0 * w 1 - v 1 * w 0 = -(w 0 * v 1 - w 1 * v 0)
    ring

private lemma q_pair_self (γ ε : ℝ) (φ : ℝ → ℝ) (v : V) :
    pairQ γ ε φ v v = 0 := by
  have hc : cross v v = 0 := by
    ext l
    have h := congrArg (fun z : V => z l) (q_cross_flip v v)
    change cross v v l = -cross v v l at h
    change cross v v l = 0
    linarith
  simp [pairQ, hc]

private lemma q_pair_flip (γ ε : ℝ) (φ : ℝ → ℝ) (v w : V) :
    pairQ γ ε φ v w = pairQ γ ε φ w v := by
  unfold pairQ
  rw [norm_sub_rev v w, q_cross_flip v w, norm_neg]
  ring

private lemma q_pair_two (γ ε : ℝ) (φ : ℝ → ℝ) (y : Gas 0) :
    pairQ γ ε φ (y 0) (y 1) = 2 * drift γ ε φ y := by
  change pairQ γ ε φ (y 0) (y 1) =
    2 * ((∑ i : Fin 2, ∑ j : Fin 2, pairQ γ ε φ (y i) (y j)) /
      (2 * Count 0 * (Count 0 - 1)))
  simp only [Fin.sum_univ_two, q_pair_self]
  rw [q_pair_flip γ ε φ (y 1) (y 0)]
  norm_num [Count] <;> ring

private lemma q_pair_continuous (γ : ℝ) (he : 0 < ε)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (i j : Idx n) :
    Continuous (fun x : Gas n => pairQ γ ε φ (x i) (x j)) := by
  let p : Gas n → Gas 0 := fun x l => x (if l = 0 then i else j)
  have hp : Continuous p := by
    apply continuous_pi
    intro l
    exact continuous_apply (if l = 0 then i else j)
  have hq : (fun x : Gas n => pairQ γ ε φ (x i) (x j)) =
      (fun x : Gas n => 2 * drift γ ε φ (p x)) := by
    funext x
    simpa [p, show (1 : Idx 0) ≠ 0 by decide] using
      q_pair_two γ ε φ (p x)
  rw [hq]
  exact continuous_const.mul ((Soft.drift_continuous (n := 0) γ he hφ).comp hp)

theorem drift_sum (hu : ContDiff ℝ ∞ u) (hk : 5 ≤ k) (he : 0 < ε) (α : ℝ) :
    shellTest u (drift (-2-α) ε (fun s => s^k)) =
    (∑ i, ∑ j, shellTest u (fun x => changeQ α ε k (x i) (x j))) /
      (2 * Count n * (Count n - 1)) := by
  have hφ : ContDiff ℝ 2 (fun s : ℝ => s^k) :=
    (unshifted_smooth (k := k) (by linarith)).1
  let g : Idx n → Idx n → Field n :=
    fun i j x => u x ^ 2 * changeQ α ε k (x i) (x j)
  have hi (i j : Idx n) : Integrable (g i j) (πN n) := by
    have hc : Continuous (g i j) :=
      (hu.continuous.pow 2).mul (q_pair_continuous (-2-α) he hφ i j)
    exact memLp_one_iff_integrable.mp (shell_bounded hc 1)
  unfold shellTest drift
  simp only [← mul_div_assoc, Finset.mul_sum, integral_div]
  congr 1
  change (∫ x, ∑ i, ∑ j, g i j x ∂πN n) =
    ∑ i, ∑ j, ∫ x, g i j x ∂πN n
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    apply integral_finsetSum
    intro j _
    exact hi i j
  · intro i _
    apply integrable_finsetSum
    intro j _
    exact hi i j

end Cluster

end Landau
