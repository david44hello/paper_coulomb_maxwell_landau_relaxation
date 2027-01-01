-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The arbitrary positive clock version of the polynomial comparison. -/
theorem power_clock {h P : ℝ → ℝ} {κ δ t : ℝ}
    (hk : 0 < κ) (hd : 0 < δ) (ht : 0 < t) (hp : 0 < P t)
    (hp0 : P 0 = 0) (hc : ContinuousOn P (Icc 0 t))
    (hn : ∀ s ∈ Icc 0 t, 0 ≤ h s)
    (hm : AntitoneOn h (Icc 0 t))
    (step : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      h b + κ * (P b - P a) * h b ^ (1 + δ) ≤ h a) :
    h t ≤ ((2 : ℝ) ^ (1 + 2*δ) / (κ * (2 ^ δ - 1) * P t)) ^ (1 / δ) := by
  let r : ℝ := (2 : ℝ) ^ δ
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hr : 1 < r :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hd
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have htm : t ∈ Icc (0 : ℝ) t := ⟨ht.le, le_rfl⟩
  have htn : 0 ≤ h t := hn t htm
  have hbound : κ * P t * h t ^ δ ≤ 2 * r / (r - 1) := by
    by_contra! hbad
    have htpos : 0 < h t := by
      by_contra! hle
      have hz : h t = 0 := le_antisymm hle htn
      rw [hz, Real.zero_rpow hd.ne', mul_zero] at hbad
      exact (not_lt_of_ge (div_pos (mul_pos htwo hr0) hr1).le) hbad
    have iter : ∀ n : ℕ, ∃ b ∈ Icc (0 : ℝ) t, 0 < P b ∧
        2 * r / (r - 1) < κ * P b * h b ^ δ ∧
        ((n : ℝ) + 1) * h t ≤ h b := by
      intro n
      induction n with
      | zero =>
        exact ⟨t, htm, hp, hbad, by simp⟩
      | succ n ih =>
        obtain ⟨b, hb, hpb, hfail, hgrow⟩ := ih
        have hbpos : 0 < h b := htpos.trans_le (hm hb htm hb.2)
        have hqpos : 0 < P b / r := div_pos hpb hr0
        have hval : P b / r ∈ Icc (P 0) (P b) := by
          constructor
          · rw [hp0]
            exact hqpos.le
          · apply (div_le_iff₀ hr0).mpr
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hr.le hpb.le
        have hc' : ContinuousOn P (Icc (0 : ℝ) b) :=
          hc.mono (fun _ hx => ⟨hx.1, hx.2.trans hb.2⟩)
        obtain ⟨a, ha, heq⟩ := intermediate_value_Icc hb.1 hc' hval
        have hat : a ∈ Icc (0 : ℝ) t := ⟨ha.1, ha.2.trans hb.2⟩
        have hpa : 0 < P a := by
          rw [heq]
          exact hqpos
        have har : P a * r = P b := (eq_div_iff hr0.ne').mp heq
        have hforce : 1 ≤ κ * (P b - P a) * h b ^ δ := by
          calc
            (1 : ℝ) ≤ 2 := by norm_num
            _ ≤ κ * P b * h b ^ δ * (r - 1) / r :=
              (le_div_iff₀ hr0).mpr ((div_lt_iff₀ hr1).mp hfail).le
            _ = κ * (P b - P a) * h b ^ δ := by
              apply (div_eq_iff hr0.ne').mpr
              rw [← har]
              ring
        have hdouble : 2 * h b ≤ h a := by
          calc
            2 * h b = h b + 1 * h b := by ring
            _ ≤ h b + (κ * (P b - P a) * h b ^ δ) * h b :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_right hforce hbpos.le)
            _ = h b + κ * (P b - P a) * h b ^ (1 + δ) := by
              rw [Real.rpow_add hbpos, Real.rpow_one]
              ring
            _ ≤ h a := step a b ha.1 ha.2 hb.2
        refine ⟨a, hat, hpa, lt_of_lt_of_le hfail ?_, ?_⟩
        · calc
            κ * P b * h b ^ δ = κ * P a * (2 * h b) ^ δ := by
              rw [← har, Real.mul_rpow htwo.le hbpos.le]
              change κ * (P a * r) * h b ^ δ =
                κ * P a * (r * h b ^ δ)
              ring
            _ ≤ κ * P a * h a ^ δ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (mul_nonneg htwo.le hbpos.le)
                  hdouble hd.le)
                (mul_pos hk hpa).le
        · rw [Nat.cast_succ]
          calc
            ((n : ℝ) + 1 + 1) * h t =
                ((n : ℝ) + 1) * h t + h t := by ring
            _ ≤ h b + h b := add_le_add hgrow (hm hb htm hb.2)
            _ = 2 * h b := (two_mul _).symm
            _ ≤ h a := hdouble
    obtain ⟨n, hnlarge⟩ := exists_nat_gt (h 0 / h t)
    obtain ⟨b, hb, _, _, hgrow⟩ := iter n
    have htop : h b ≤ h 0 := hm ⟨le_rfl, ht.le⟩ hb hb.1
    have hlt : h 0 < (n : ℝ) * h t :=
      (div_lt_iff₀ htpos).mp hnlarge
    rw [add_mul, one_mul] at hgrow
    linarith only [hlt, hgrow, htop, htpos]
  have hpow : 2 * r ≤ (2 : ℝ) ^ (1 + 2 * δ) := by
    calc
      2 * r = (2 : ℝ) ^ (1 + δ) := by
        simp only [r, Real.rpow_add htwo, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (1 + 2 * δ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hbase : h t ^ δ ≤
      (2 : ℝ) ^ (1 + 2 * δ) / (κ * (r - 1) * P t) := by
    apply (le_div_iff₀ (mul_pos (mul_pos hk hr1) hp)).mpr
    calc
      h t ^ δ * (κ * (r - 1) * P t) =
          κ * P t * h t ^ δ * (r - 1) := by ring
      _ ≤ 2 * r := (le_div_iff₀ hr1).mp hbound
      _ ≤ (2 : ℝ) ^ (1 + 2 * δ) := hpow
  calc
    h t = (h t ^ δ) ^ (1 / δ) := by
      rw [← Real.rpow_mul htn, one_div, mul_inv_cancel₀ hd.ne',
        Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg htn δ) hbase
      (div_pos zero_lt_one hd).le

end Landau
