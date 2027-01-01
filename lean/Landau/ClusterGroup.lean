-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem group_exists (hr : 100 ≤ R) (hN : 64 * R^2 ≤ Count n) :
    ∃ A : Finset (Idx n), Group R A := by
  have hd : 1 ≤ 32 * R^2 := by
    nlinarith [sq_nonneg (R - 100)]
  have hdpos : 0 < 32 * R^2 := lt_of_lt_of_le zero_lt_one hd
  let q : ℝ := Count n / (32 * R^2)
  have hq : 2 ≤ q := by
    apply (le_div_iff₀ hdpos).2
    linarith only [hN]
  let m : ℕ := ⌊q⌋₊
  have hm : 2 ≤ m := by
    apply Nat.le_floor
    simpa using hq
  have hq0 : 0 ≤ q := by linarith only [hq]
  have hfloor : (m : ℝ) ≤ q := Nat.floor_le hq0
  have hnext : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
  have hhalf : q ≤ 2 * (m : ℝ) := by
    linarith only [hq, hnext]
  have hupper : 32 * R^2 * (m : ℝ) ≤ Count n := by
    rw [mul_comm]
    exact (le_div_iff₀ hdpos).1 hfloor
  have hlower : Count n ≤ 64 * R^2 * (m : ℝ) := by
    calc
      Count n ≤ 2 * (m : ℝ) * (32 * R^2) :=
        (div_le_iff₀ hdpos).1 hhalf
      _ = 64 * R^2 * (m : ℝ) := by ring
  have hmR : (m : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    calc
      (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
      _ ≤ 32 * R^2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)
      _ ≤ Count n := hupper
  have hmN : m ≤ n + 2 := by
    exact_mod_cast hmR
  let e : Fin m ↪ Idx n :=
    { toFun := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩
      inj' := by
        intro i j hij
        apply Fin.ext
        exact congrArg (fun t : Idx n => t.val) hij }
  let A : Finset (Idx n) := Finset.univ.map e
  have hA : A.card = m := by
    simp [A]
  refine ⟨A, ⟨hN, ?_, ?_, ?_⟩⟩
  · simpa only [hA] using hm
  · simpa only [hA] using hlower
  · simpa only [hA] using hupper

end Cluster

end Landau
