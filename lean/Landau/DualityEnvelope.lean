-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

theorem lipschitz_approx (hk : 0 < K) (hb : Below K a) (hc : UniformContinuous a)
    (he : 0 < ε) :
    ∃ (g : V → ℝ) (L : ℝ), 0 < L ∧ Lip L g ∧ Below K g ∧ ∀ x, |g x - a x| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc ε he
  let L : ℝ := 2 * K / δ
  have hL : 0 < L := div_pos (mul_pos (by norm_num) hk) hδ
  have hLδ : L * δ = 2 * K := div_mul_cancel₀ (2 * K) hδ.ne'
  let g : V → ℝ := fun x => ⨅ y : V, a y + L * dist x y
  have hlow (x y : V) : -K ≤ a y + L * dist x y := by
    exact (abs_le.mp (hb y)).1.trans
      (le_add_of_nonneg_right (mul_nonneg hL.le dist_nonneg))
  have hbound (x : V) :
      BddBelow (Set.range (fun y : V => a y + L * dist x y)) := by
    refine ⟨-K, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hlow x y
  have hle (x y : V) : g x ≤ a y + L * dist x y :=
    ciInf_le (hbound x) y
  have hmin (x : V) {c : ℝ} (h : ∀ y : V, c ≤ a y + L * dist x y) :
      c ≤ g x := by
    exact le_ciInf h
  have hdiag (x : V) : g x ≤ a x := by
    simpa only [dist_self, mul_zero, add_zero] using hle x x
  have happrox (x : V) : a x - ε ≤ g x := by
    apply hmin x
    intro y
    by_cases h : dist x y < δ
    · have hclose : dist (a x) (a y) < ε := hcont h
      rw [Real.dist_eq] at hclose
      have hnonneg : 0 ≤ L * dist x y := mul_nonneg hL.le dist_nonneg
      linarith only [(abs_lt.mp hclose).2, hnonneg]
    · have hlarge := mul_le_mul_of_nonneg_left (le_of_not_gt h) hL.le
      linarith only [hlarge, hLδ, (abs_le.mp (hb x)).2,
        (abs_le.mp (hb y)).1, he]
  have hdiff (x z : V) : g x - L * dist x z ≤ g z := by
    apply hmin z
    intro y
    have htri := mul_le_mul_of_nonneg_left (dist_triangle x z y) hL.le
    linarith only [hle x y, htri]
  refine ⟨g, L, hL, ?_, ?_, ?_⟩
  · intro x z
    have hxz := hdiff x z
    have hzx := hdiff z x
    rw [dist_comm z x] at hzx
    rw [← dist_eq_norm, abs_le]
    constructor <;> linarith only [hxz, hzx]
  · intro x
    exact abs_le.mpr ⟨hmin x (hlow x), (hdiag x).trans (abs_le.mp (hb x)).2⟩
  · intro x
    rw [abs_le]
    constructor <;> linarith only [happrox x, hdiag x, he]

end Duality

end Landau
