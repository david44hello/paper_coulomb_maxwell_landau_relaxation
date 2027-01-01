-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem exponential_propagate {c a q A : ℝ} (hc : 0 < c) (ha : 0 < a) (hq : 0 < q)
    (hA : 1 ≤ A) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ (H M : ℝ → ℝ) (D : ℝ → ℝ≥0∞) (B : ℝ),
      Balance H D → 1 ≤ B → H 0 ≤ B →
      (∀ t, 0 ≤ t → H t ≤ M t ∧ M t ≤ B) →
      (∀ t, 0 ≤ t → 0 < H t →
        ENNReal.ofReal (c * H t / (1 + 2/a * log (A * M t / H t)) ^ q) ≤ D t) →
      ∀ t : ℝ, 0 ≤ t → H t ≤ K * B * exp (-(k * t ^ (1/(q+1)))) := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hfac : 0 < 2 / a := by positivity
  have hC : 0 < 1 + 2 / a := add_pos zero_lt_one hfac
  let κ : ℝ := c / (1 + 2 / a) ^ q
  have hk : 0 < κ := div_pos hc (Real.rpow_pos_of_pos hC q)
  refine ⟨exp 1 * (A + 1), Balance.logRate q * κ ^ (1 / (q + 1)),
    by positivity,
    mul_pos (Balance.logRate_bounds hq).1 (Real.rpow_pos_of_pos hk _), ?_⟩
  intro H M D B h hB h0 hM hD t ht
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hAB : 1 ≤ A * B := by
    calc
      1 ≤ B := hB
      _ = 1 * B := (one_mul B).symm
      _ ≤ A * B := mul_le_mul_of_nonneg_right hA hBpos.le
  have low : ∀ᵐ s ∂volume, 0 ≤ s → 0 < H s →
      ENNReal.ofReal (κ * H s * (log (exp 1 + A * B / H s)) ^ (-q)) ≤ D s := by
    refine Filter.Eventually.of_forall ?_
    intro s hs hp
    obtain ⟨hle, hub⟩ := hM s hs
    have hratio : 1 ≤ A * M s / H s := by
      apply (le_div_iff₀ hp).2
      rw [one_mul]
      calc
        H s ≤ M s := hle
        _ = 1 * M s := (one_mul _).symm
        _ ≤ A * M s := mul_le_mul_of_nonneg_right hA (hp.le.trans hle)
    have hratio' : A * M s / H s ≤ exp 1 + A * B / H s := by
      calc
        A * M s / H s ≤ A * B / H s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hub hApos.le) hp.le
        _ ≤ exp 1 + A * B / H s := le_add_of_nonneg_left (Real.exp_pos _).le
    have hlog : 1 ≤ log (exp 1 + A * B / H s) := by
      calc
        (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
        _ ≤ log (exp 1 + A * B / H s) :=
          Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))
    have hL : 0 < log (exp 1 + A * B / H s) :=
      lt_of_lt_of_le zero_lt_one hlog
    have hlog' : log (A * M s / H s) ≤ log (exp 1 + A * B / H s) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hratio) hratio'
    have hd : 0 < 1 + 2 / a * log (A * M s / H s) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hfac.le (Real.log_nonneg hratio))
    have hdle : 1 + 2 / a * log (A * M s / H s) ≤
        (1 + 2 / a) * log (exp 1 + A * B / H s) := by
      rw [add_mul, one_mul]
      exact add_le_add hlog (mul_le_mul_of_nonneg_left hlog' hfac.le)
    apply le_trans _ (hD s hs hp)
    apply ENNReal.ofReal_le_ofReal
    calc
      κ * H s * (log (exp 1 + A * B / H s)) ^ (-q) =
          c * H s / ((1 + 2 / a) * log (exp 1 + A * B / H s)) ^ q := by
        rw [Real.rpow_neg hL.le, Real.mul_rpow hC.le hL.le]
        have hCq : 0 < (1 + 2 / a) ^ q := Real.rpow_pos_of_pos hC q
        have hLq : 0 < (log (exp 1 + A * B / H s)) ^ q :=
          Real.rpow_pos_of_pos hL q
        unfold κ
        field_simp <;> ring
      _ ≤ c * H s / (1 + 2 / a * log (A * M s / H s)) ^ q :=
        div_le_div_of_nonneg_left (mul_nonneg hc.le hp.le)
          (Real.rpow_pos_of_pos hd q) (Real.rpow_le_rpow hd.le hdle hq.le)
  have hbound := h.stretched hq hk hAB low ht
  rw [Real.mul_rpow hk.le ht,
    ← mul_assoc (Balance.logRate q) (κ ^ (1 / (q + 1))) (t ^ (1 / (q + 1)))] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  calc
    exp 1 * (A * B + H 0) ≤ exp 1 * (A * B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h0) (Real.exp_pos _).le
    _ = exp 1 * (A + 1) * B := by ring

end Landau
