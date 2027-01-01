-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma absorb_square_bound (a b t C : ℝ) (hC : 0 ≤ C) :
    C * (a + b * t) ^ 2 ≤ 2 * C * a ^ 2 + 2 * C * t ^ 2 * b ^ 2 := by
  calc
    _ = 2 * C * a ^ 2 + 2 * C * t ^ 2 * b ^ 2 - C * (a - b * t) ^ 2 := by
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg hC (sq_nonneg _))

private lemma absorb_rpow_half_sq {x s : ℝ} (hx : 0 < x) :
    (x ^ (s / 2)) ^ 2 = x ^ s := by
  rw [pow_two, ← Real.rpow_add hx, show s / 2 + s / 2 = s by ring]

theorem absorb_moment_sum {s c C : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (X : Idx n → ℝ), (∀ i, 1 ≤ X i) →
      (∑ i, X i) ≤ 4 * Count n →
      C * (∑ i, X i^(s/2))^2 ≤ c * Count n * (∑ i, X i^s) + K * Count n^2 := by
  let R : ℝ := max 1 (8 * C / c)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRc : 8 * C ≤ R * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  let T : ℝ := R ^ (s / 2)
  have hT : 0 < T := Real.rpow_pos_of_pos hR _
  refine ⟨2 * C * T ^ 2, by positivity, ?_⟩
  intro n X hX hsum
  let A : Finset (Idx n) := Finset.univ.filter (fun i => R < X i)
  let f : Idx n → ℝ := fun i => X i ^ (s / 2)
  have hx (i : Idx n) : 0 < X i := lt_of_lt_of_le zero_lt_one (hX i)
  have hf (i : Idx n) : 0 ≤ f i := Real.rpow_nonneg (hx i).le _
  have hpow (i : Idx n) : 0 ≤ X i ^ s := Real.rpow_nonneg (hx i).le _
  have hN : 0 ≤ Count n := by
    unfold Count
    positivity
  have hcount : ((Finset.univ : Finset (Idx n)).card : ℝ) = Count n := by
    simp [Idx, Count]
  have hcard : (A.card : ℝ) * R ≤ 4 * Count n := by
    calc
      (A.card : ℝ) * R = ∑ _i ∈ A, R := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, X i := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, X i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun i _ _ => (hx i).le)
      _ ≤ _ := hsum
  have hcoeff : 2 * C * (A.card : ℝ) ≤ c * Count n := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 by norm_num)
    calc
      4 * (2 * C * (A.card : ℝ)) = 8 * C * (A.card : ℝ) := by ring
      _ ≤ R * c * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hRc (by positivity)
      _ = c * ((A.card : ℝ) * R) := by ring
      _ ≤ c * (4 * Count n) := mul_le_mul_of_nonneg_left hcard hc.le
      _ = 4 * (c * Count n) := by ring
  have hcs : (∑ i ∈ A, f i) ^ 2 ≤
      (A.card : ℝ) * (∑ i ∈ A, (f i) ^ 2) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f)
  have hsq : (∑ i ∈ A, (f i) ^ 2) ≤ ∑ i, X i ^ s := by
    calc
      (∑ i ∈ A, (f i) ^ 2) = ∑ i ∈ A, X i ^ s := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact absorb_rpow_half_sq (hx i)
      _ ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun i _ _ => hpow i)
  have hhigh : 2 * C * (∑ i ∈ A, f i) ^ 2 ≤
      c * Count n * (∑ i, X i ^ s) := by
    calc
      _ ≤ 2 * C * ((A.card : ℝ) * (∑ i ∈ A, (f i) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * C * (A.card : ℝ) * (∑ i ∈ A, (f i) ^ 2) :=
        (mul_assoc _ _ _).symm
      _ ≤ _ :=
        mul_le_mul hcoeff hsq
          (Finset.sum_nonneg (fun i _ => sq_nonneg (f i)))
          (mul_nonneg hc.le hN)
  have hsplit : (∑ i, f i) ≤ (∑ i ∈ A, f i) + Count n * T := by
    calc
      (∑ i, f i) ≤ ∑ i, ((if R < X i then f i else 0) + T) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : R < X i
        · rw [if_pos hi]
          exact le_add_of_nonneg_right hT.le
        · rw [if_neg hi, zero_add]
          exact Real.rpow_le_rpow (hx i).le (le_of_not_gt hi)
            (show 0 ≤ s / 2 by positivity)
      _ = (∑ i ∈ A, f i) + Count n * T := by
        dsimp only [A]
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, hcount]
  have hnonneg : 0 ≤ ∑ i, f i := Finset.sum_nonneg (fun i _ => hf i)
  change C * (∑ i, f i) ^ 2 ≤
    c * Count n * (∑ i, X i ^ s) + 2 * C * T ^ 2 * Count n ^ 2
  calc
    _ ≤ C * ((∑ i ∈ A, f i) + Count n * T) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hsplit 2) hC.le
    _ ≤ 2 * C * (∑ i ∈ A, f i) ^ 2 + 2 * C * T ^ 2 * Count n ^ 2 :=
      absorb_square_bound _ _ _ _ hC.le
    _ ≤ _ := add_le_add hhigh le_rfl

end Landau
