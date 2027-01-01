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

theorem regime_limit (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k)
    (ha0 : 0 < a) (ha1 : a ≤ 1/4) :
    ∀ᶠ R : ℝ in atTop, Regime R (thickness α k R) a ∧
      0 < admixture k R ∧ admixture k R < 1 ∧
      (-(log (a * thickness α k R ^ 3))) ≤ 16 * R^2 := by
  have hk5 : 5 < k := by
    have hdiv : (4 : ℝ) ≤ 4 / α :=
      (le_div_iff₀ ha).2 (by linarith)
    unfold kStar at hk
    linarith
  let q : ℝ := (2*k+2)/(2+α)
  have hq : 2 ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ (by linarith : 0 < 2 + α)).2
    linarith
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    eventually_ge_atTop (1 / a), eventually_ge_atTop (3 * q),
    eventually_ge_atTop (-log a)] with R hR hRa hRq hRlog
  have hpos : 0 < R := by linarith
  have hR1 : 1 < R := by linarith
  have hδ : 0 < thickness α k R := by
    unfold thickness
    exact Real.rpow_pos_of_pos hpos _
  have hscale : R * thickness α k R ≤ a := by
    change R * R ^ (-q) ≤ a
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hpos q)).2
    have hpow : R ^ 2 ≤ R ^ q := by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hR1.le hq
    have hmul : 1 ≤ R * a := (div_le_iff₀ ha0).1 hRa
    calc
      R = 1 * R := (one_mul R).symm
      _ ≤ (R * a) * R := mul_le_mul_of_nonneg_right hmul hpos.le
      _ = a * R ^ 2 := by ring
      _ ≤ a * R ^ q := mul_le_mul_of_nonneg_left hpow ha0.le
  refine ⟨⟨hR, hδ, hscale, ha1⟩, ?_, ?_, ?_⟩
  · unfold admixture
    exact Real.rpow_pos_of_pos hpos _
  · unfold admixture
    calc
      R ^ (-(2*k-2)) < R ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hR1 (by linarith)
      _ = 1 := Real.rpow_zero R
  · have hlogδ : log (thickness α k R) = -q * log R := by
      change log (R ^ (-q)) = -q * log R
      exact Real.log_rpow hpos (-q)
    have hlog : log R ≤ R := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hbound : 3 * q * log R ≤ R * R :=
      mul_le_mul hRq hlog (Real.log_nonneg hR1.le) hpos.le
    calc
      -(log (a * thickness α k R ^ 3)) =
          -log a + 3 * q * log R := by
            rw [Real.log_mul ha0.ne' (pow_ne_zero 3 hδ.ne'),
              Real.log_pow, hlogδ]
            push_cast
            ring
      _ ≤ R + R * R := add_le_add hRlog hbound
      _ ≤ 16 * R^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hR1.le hpos.le]

end Cluster

end Landau
