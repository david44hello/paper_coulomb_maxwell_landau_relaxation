-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmallStatic
public import Landau.PowerCut
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Both optimized power estimates of Theorem 3.3 and the weighted cutoff estimate. -/
theorem power_static {γ C : ℝ} (hc : 0 < C) (hm : Master γ C) {k : ℝ} (hk : 1 < k) :
    ∃ ck : ℝ, 0 < ck ∧
    ∀ (m : ℕ), 4 ≤ m → ∀ F : Field m, Good F → ∀ d : ℝ, atCost γ F d →
      (∀ K : ℝ, 0 ≤ K → Capped (πN m) F K →
        ck * h (πN m) F ^ (1 + |γ|/(2*(k-1))) /
          ((1+K) * moment (πN m) F k) ^ (|γ|/(2*(k-1))) ≤ d) ∧
      (∀ L : ℝ, 48 ≤ L →
        h (πN m) F ≤ (C+2) * L ^ (|γ|/2) * d +
          (C+2) * 7 ^ (k-1) * L ^ (-(k-1)) * totalPower F k) ∧
      ck * h (πN m) F ^ (1 + |γ|/(2*(k-1))) /
        totalPower F k ^ (|γ|/(2*(k-1))) ≤ d := by
  have hr : 0 < k - 1 := sub_pos.mpr hk
  have hp : 0 ≤ |γ|/2 := by positivity
  obtain ⟨ck, hck, cut⟩ := power_cut hr hp (show 1 ≤ C+2 by linarith)
    (show (1 : ℝ) ≤ 7 by norm_num)
  refine ⟨ck,hck,?_⟩
  intro m hn F hg d hd
  haveI := gas_probability m
  have hH : 0 ≤ h (πN m) F := div_nonneg (H_nonneg hg.1) (count_pos m).le
  obtain ⟨hM,hU⟩ := power_lower hg hk
  have hpw := fun L hL => master_power hc hm hn hg hd hk (L := L) hL
  have ha : |γ| / 2 / (k-1) = |γ| / (2*(k-1)) := by field_simp <;> ring
  rw [ha] at cut
  rcases hH.eq_or_lt with hzero | hpos
  · have hpow : 0 < 1 + |γ|/(2*(k-1)) := by positivity
    refine ⟨?_, hpw, ?_⟩
    · intro K hK hcap
      rw [← hzero, Real.zero_rpow hpow.ne', mul_zero, zero_div]
      exact hd.1
    · rw [← hzero, Real.zero_rpow hpow.ne', mul_zero, zero_div]
      exact hd.1
  refine ⟨?_, hpw, cut _ _ _ hpos hd.1 (by unfold totalPower; linarith) hpw⟩
  intro K hK hcap
  refine cut _ _ _ hpos hd.1 ?_ ?_
  · nlinarith [entropy_cap hg.1 hcap]
  intro L hL
  refine (master_capped hc hm hn hg hd hK hcap hL).trans ?_
  apply add_le_add le_rfl
  have ht := polynomial_tail hg.1 hk (show 0 < L by linarith)
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ (C+2)*(1+K) by positivity)).trans
    (le_of_eq (by ring))

end Landau
