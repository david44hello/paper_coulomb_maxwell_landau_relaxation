-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem stationary_exponential {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      exp (-(a * t^q)) ≤ C * exp (-(a/2^q * (1+t)^q)) := by
  refine ⟨exp a, Real.exp_pos a, ?_⟩
  intro t ht
  rw [← Real.exp_add, Real.exp_le_exp]
  have htwo : 0 < (2 : ℝ)^q :=
    Real.rpow_pos_of_pos (by norm_num) q
  have bound (u : ℝ) (hu : 0 ≤ u) (htu : 1 + t ≤ 2 * u) :
      a / 2^q * (1+t)^q ≤ a * u^q := by
    have hp : (1+t)^q ≤ (2*u)^q :=
      Real.rpow_le_rpow (by linarith) htu hq.le
    calc
      a / 2^q * (1+t)^q ≤ a / 2^q * (2*u)^q :=
        mul_le_mul_of_nonneg_left hp (div_pos ha htwo).le
      _ = a * u^q := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu,
          ← mul_assoc, div_mul_cancel₀ _ htwo.ne']
  rcases le_total t 1 with h | h
  · have hb := bound 1 zero_le_one (by linarith)
    rw [Real.one_rpow, mul_one] at hb
    have hn : 0 ≤ a * t^q :=
      mul_nonneg ha.le (Real.rpow_nonneg ht q)
    linarith
  · have hb := bound t ht (by linarith)
    linarith

theorem polynomial_normalization {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    {x m A B t : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (ha : 0 ≤ A)
    (hB : 0 < B) (hxa : x ≤ A) (ht : 0 ≤ t) (hmt : m ≤ B * (1+t)) :
    c * ((1+A)*B) ^ (-δ) * (1+t)^(-δ) * x ^ (1+δ) ≤
      c * x * (min 1 x)^δ / m^δ := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    rw [Real.zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)]
    simp
  have hK : 0 < (1+A)*B := mul_pos (by linarith) hB
  have hT : 0 < 1+t := by linarith
  have hmin : 0 ≤ min 1 x := le_min zero_le_one hx
  have hbound : x ≤ min 1 x * (1+A) := by
    rcases le_total x 1 with h | h
    · rw [min_eq_right h]
      exact le_mul_of_one_le_right hx (by linarith)
    · rw [min_eq_left h, one_mul]
      linarith
  have hprod : x * m ≤ min 1 x * ((1+A)*B) * (1+t) := by
    calc
      x * m ≤ min 1 x * (1+A) * (B * (1+t)) :=
        mul_le_mul hbound hmt hm.le (mul_nonneg hmin (by linarith))
      _ = min 1 x * ((1+A)*B) * (1+t) := by ring
  have hp := Real.rpow_le_rpow (mul_nonneg hx hm.le) hprod hd.le
  rw [Real.mul_rpow hx hm.le,
    Real.mul_rpow (mul_nonneg hmin hK.le) hT.le,
    Real.mul_rpow hmin hK.le] at hp
  have hscaled :
      x^δ * m^δ / (1+t)^δ / ((1+A)*B)^δ ≤ (min 1 x)^δ := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hK δ)).2
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hT δ)).2
    exact hp
  rw [Real.rpow_neg hK.le, Real.rpow_neg hT.le,
    Real.rpow_add hpos, Real.rpow_one]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hm δ)).2
  calc
    _ = c * x * (x^δ * m^δ / (1+t)^δ / ((1+A)*B)^δ) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ c * x * (min 1 x)^δ :=
      mul_le_mul_of_nonneg_left hscaled (mul_nonneg hc.le hx)

end Landau
