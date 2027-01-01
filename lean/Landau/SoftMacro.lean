-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem sum_comparison {x : Gas n} (hx : x ∈ shell n) {A B b : ℝ} (hb : 0 < b)
    {u : Field n} (hφ : testPower k φ)
    (hpaid : totalQ (paid γ ε σ Λ b φ) x ≤ A+B*levelMoment k x)
    (hp : ∀ i j, u x ^ 2 * pairQ γ ε φ (x i) (x j) ≤
      u x ^ 2 * paid γ ε σ Λ b φ (x i) (x j) +
      b * softCoeff γ ε i j x * ‖rotation u i j x‖ ^ 2 + boundary γ ε σ Λ φ u i j x) :
    u x ^ 2 * drift γ ε φ x ≤
      A * u x ^ 2 + B * (u x ^ 2 * radial φ x) +
      (b / (2 * Count n * (Count n - 1))) * fullAngular γ ε u x +
      aggregate (1 / (2 * Count n * (Count n - 1))) (boundary γ ε σ Λ φ u) x := by
  have hc : 1 < Count n := by
    unfold Count
    exact_mod_cast (show 1 < n + 2 by omega)
  have hden : 0 < 2 * Count n * (Count n - 1) := by
    exact mul_pos (mul_pos (by norm_num) (lt_trans zero_lt_one hc)) (sub_pos.mpr hc)
  have hrad : radial φ x = levelMoment k x := by
    unfold radial levelMoment
    refine congrArg (fun z : ℝ => z / Count n) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    exact hφ.2.2 (‖x i‖ ^ 2) (sq_nonneg _)
  have hsum :
      u x ^ 2 * (∑ i, ∑ j, pairQ γ ε φ (x i) (x j)) ≤
        u x ^ 2 * (∑ i, ∑ j, paid γ ε σ Λ b φ (x i) (x j)) +
        b * fullAngular γ ε u x +
        (∑ i, ∑ j, boundary γ ε σ Λ φ u i j x) := by
    unfold fullAngular
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa only [mul_assoc] using hp i j
  have hscaled :
      u x ^ 2 * drift γ ε φ x ≤
        u x ^ 2 * totalQ (paid γ ε σ Λ b φ) x +
        (b / (2 * Count n * (Count n - 1))) * fullAngular γ ε u x +
        aggregate (1 / (2 * Count n * (Count n - 1))) (boundary γ ε σ Λ φ u) x := by
    unfold drift totalQ aggregate
    convert div_le_div_of_nonneg_right hsum hden.le using 1 <;> ring
  have hmain :
      u x ^ 2 * totalQ (paid γ ε σ Λ b φ) x ≤
        A * u x ^ 2 + B * (u x ^ 2 * radial φ x) := by
    rw [hrad]
    calc
      _ ≤ u x ^ 2 * (A + B * levelMoment k x) :=
        mul_le_mul_of_nonneg_left hpaid (sq_nonneg _)
      _ = _ := by ring
  exact hscaled.trans (add_le_add (add_le_add hmain le_rfl) le_rfl)

end Soft

end Landau
