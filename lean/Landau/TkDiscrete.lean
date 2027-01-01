-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem slope_lower (m : ℝ → ℝ)
    (hm : ∀ a r : ℝ, 0 ≤ a → 0 < r → 2*m (a+r) ≤ m a + m (a+2*r))
    (ht : 0 < h) (k : ℕ) :
    (m (h+h) - m (h+h+h/((k:ℝ)+1))) / (h/((k:ℝ)+1)) ≤
      (m h - m (h+h)) / h := by
  let δ : ℝ := h / ((k : ℝ) + 1)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos ht hk
  have hmul : ((k : ℝ) + 1) * δ = h := by
    unfold δ
    rw [mul_comm, div_mul_cancel₀ _ hk.ne']
  let x : ℕ → ℝ := fun j => h + (j : ℝ) * δ
  have hx (j : ℕ) : x (j + 1) = x j + δ := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have hx0 : x 0 = h := by simp [x]
  have hxk : x (k + 1) = h + h := by
    simp only [x, Nat.cast_add, Nat.cast_one, hmul]
  let b : ℕ → ℝ := fun j => m (x j)
  let d : ℕ → ℝ := fun j => b j - b (j + 1)
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro j
    have hxj : 0 ≤ x j :=
      add_nonneg ht.le (mul_nonneg (Nat.cast_nonneg j) hδ.le)
    have hmid := hm (x j) δ hxj hδ
    change m (x (j + 1)) - m (x (j + 1 + 1)) ≤
      m (x j) - m (x (j + 1))
    rw [hx (j + 1), hx j, show x j + δ + δ = x j + 2 * δ by ring]
    linarith only [hmid]
  have hsum : ((k : ℝ) + 1) * d (k + 1) ≤ b 0 - b (k + 1) := by
    calc
      ((k : ℝ) + 1) * d (k + 1) =
          ∑ _j ∈ Finset.range (k + 1), d (k + 1) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.range (k + 1), d j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hd (Finset.mem_range.mp hj).le
      _ = b 0 - b (k + 1) := by
        unfold d
        rw [Finset.sum_range_sub']
  have hbound : d (k + 1) / δ ≤ (b 0 - b (k + 1)) / h := by
    apply (div_le_div_iff₀ hδ ht).2
    calc
      d (k + 1) * h = ((k : ℝ) + 1) * d (k + 1) * δ := by
        rw [mul_comm ((k : ℝ) + 1), mul_assoc, hmul]
      _ ≤ (b 0 - b (k + 1)) * δ :=
        mul_le_mul_of_nonneg_right hsum hδ.le
  unfold d b at hbound
  rw [hx (k + 1), hxk, hx0] at hbound
  exact hbound

end TimeStep

end Landau
