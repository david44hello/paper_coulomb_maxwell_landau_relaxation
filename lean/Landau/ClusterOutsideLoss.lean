-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterLossSplit
public import Landau.ClusterBulkTests
public import Landau.ClusterPowerCost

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

private lemma outside_loss_integral {q s p : Field n} {D S P : ℝ}
    (hu : Continuous u) (hs : Continuous s) (hp : Continuous p)
    (hq : Integrable (fun x => u x ^ 2 * q x) (πN n))
    (hD : 0 ≤ D)
    (hb : ∀ x, u x ≠ 0 → -q x ≤ D * (1 + s x + p x))
    (hsb : shellTest u s ≤ S * normMass u)
    (hpb : shellTest u p ≤ P * normMass u) :
    -(D * (1 + S + P) * normMass u) ≤ shellTest u q := by
  have h0 : Integrable (fun x => u x ^ 2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hu.pow 2) 1)
  have h1 : Integrable (fun x => u x ^ 2 * s x) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded ((hu.pow 2).mul hs) 1)
  have h2 : Integrable (fun x => u x ^ 2 * p x) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded ((hu.pow 2).mul hp) 1)
  have h01 : Integrable (fun x => u x ^ 2 + u x ^ 2 * s x) (πN n) :=
    h0.add h1
  have hsum : Integrable
      (fun x => u x ^ 2 + u x ^ 2 * s x + u x ^ 2 * p x) (πN n) :=
    h01.add h2
  have hle : -shellTest u q ≤
      D * (normMass u + shellTest u s + shellTest u p) := by
    unfold shellTest normMass
    rw [← integral_neg, ← integral_add h0 h1, ← integral_add h01 h2,
      ← integral_const_mul]
    refine integral_mono hq.neg (hsum.const_mul D) ?_
    intro x
    change -(u x ^ 2 * q x) ≤
      D * (u x ^ 2 + u x ^ 2 * s x + u x ^ 2 * p x)
    by_cases hx : u x = 0
    · simp [hx]
    calc
      -(u x ^ 2 * q x) = u x ^ 2 * (-q x) := by ring
      _ ≤ u x ^ 2 * (D * (1 + s x + p x)) :=
        mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg _)
      _ = D * (u x ^ 2 + u x ^ 2 * s x + u x ^ 2 * p x) := by ring
  have hbound : -shellTest u q ≤ D * (1 + S + P) * normMass u := by
    calc
      -shellTest u q ≤ D * (normMass u + shellTest u s + shellTest u p) := hle
      _ ≤ D * (normMass u + S * normMass u + P * normMass u) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsb) hpb) hD
      _ = D * (1 + S + P) * normMass u := by ring
  simpa only [neg_neg] using neg_le_neg hbound

theorem outside_loss (proj : ProjectionLaw) (hk : 5 ≤ k) :
    ∃ W : ℝ, 0 < W ∧ ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
    {ν : Measure (Data A)} {R δ a α ε : ℝ} {f : V → ℝ},
    Polar r ν → Regime R δ a → Group R A → Profile R δ a f →
    0 < α → α ≤ 1 → 0 < ε → ∀ i ∈ A, ∀ j ∉ A,
    -(W * R^(2*k-2) * normMass (packet A f)) ≤
      shellTest (packet A f) (fun x => changeQ α ε k (x i) (x j)) := by
  obtain ⟨P, hP, hpower⟩ := outside_power proj hk
  obtain ⟨S, hS, hsing⟩ := outside_singular proj
  obtain ⟨C, hC, henv⟩ := mixed_envelope hk
  refine ⟨C * (1 + S + P), by positivity, ?_⟩
  intro n m A r ν R δ a α ε f hpol h hA hf ha ha' he i hi j hj
  have hu : ContDiff ℝ ∞ (packet A f) := packet_smooth hf.smooth A
  have hjc : Continuous (fun x : Gas n => x j) := continuous_apply j
  have hpow : Continuous (fun x : Gas n => ‖x j‖^(2*k)) :=
    (unshifted_smooth (k := 2*k) (by linarith only [hk])).1.continuous.comp hjc.norm
  have hD : 0 ≤ C * R^(2*k-2) :=
    mul_nonneg hC.le (Real.rpow_nonneg h.bounds.1.le _)
  rw [mul_right_comm C (1 + S + P) (R^(2*k-2))]
  refine outside_loss_integral
    (u := packet A f)
    (q := fun x => changeQ α ε k (x i) (x j))
    (s := fun x => singular α ε (x i) (x j))
    (p := fun x => ‖x j‖^(2*k))
    (D := C * R^(2*k-2)) (S := S) (P := P)
    hu.continuous (singular_cont α he i j) hpow
    (shell_test_int hu hk α he i j) hD ?_
    (hsing hpol h hA hf ha ha' he i hi j hj)
    (hpower hpol h hA hf j hj)
  intro x hx
  have hxi : x i ∈ slab R δ a := (packet_bound hf A x).2 hx i hi
  have hv : ‖x i‖ ≤ 2*R := (slab_size h hxi).2
  exact henv R h.large α ha ha' ε he (x i) (x j) hv

end Cluster

end Landau
