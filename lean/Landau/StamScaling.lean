-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma ss_log_le {x S : ℝ} (hx : 0 < x) (hS : 0 < S) :
    Real.log x ≤ Real.log S + x / S - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hS)
  rw [Real.log_div hx.ne' hS.ne'] at h
  linarith

private lemma ss_log_split {S u J : ℝ} (hs : 1 ≤ S) (hu : 0 < u) (hu' : u ≤ 1)
    (hJ : 0 ≤ J) :
    Real.log (1 + J) ≤ 2 * Real.log S + 1 / u / S + u * J / S := by
  have hS : 0 < S := by linarith
  have hu0 : u ≠ 0 := hu.ne'
  have huJ : 0 ≤ u * J := mul_nonneg hu.le hJ
  have hv : 0 < 1 / u := one_div_pos.mpr hu
  have hw : 0 < 1 + u * J := by linarith
  have h1 : 1 + J ≤ 1 / u * (1 + u * J) := by
    have hc : 1 / u * u = 1 := by field_simp
    have e : 1 / u * (1 + u * J) = 1 / u + J := by
      linear_combination J * hc
    have h1u : 1 ≤ 1 / u := by
      rw [le_div_iff₀ hu]
      linarith
    rw [e]
    linarith
  have h2 : Real.log (1 + J) ≤ Real.log (1 / u) + Real.log (1 + u * J) := by
    rw [← Real.log_mul hv.ne' hw.ne']
    exact Real.log_le_log (by linarith) h1
  have h3 := ss_log_le hv hS
  have h4 := ss_log_le hw hS
  have h5 : (1 + u * J) / S = 1 / S + u * J / S := add_div _ _ _
  have h6 : 1 / S ≤ 1 := by
    rw [div_le_one hS]
    exact hs
  rw [h5] at h4
  linarith

theorem stam_scaling {d q D S u J H : ℝ} (hd : 3 ≤ d) (hd' : d ≤ 5)
    (hq : 0 < q) (hD : 0 ≤ D) (hs : 1 ≤ S) (hu : 0 < u) (hu' : u ≤ 1)
    (hj : J = 4/(d*(d-2))/q * D) (hh : H ≤ d/2 * log (1+J)) :
    q*H ≤ 10 * log S * q + 10/S * (q/u + u*D) := by
  have hS : 0 < S := by linarith
  have hdd : 0 < d * (d - 2) := mul_pos (by linarith) (by linarith)
  have ha0 : 0 ≤ 4 / (d * (d - 2)) := div_nonneg (by norm_num) hdd.le
  have ha2 : 4 / (d * (d - 2)) ≤ 2 := by
    rw [div_le_iff₀ hdd]
    nlinarith [mul_self_nonneg (d - 3)]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 / (d * (d - 2)) := ⟨_, rfl⟩
  rw [← ha] at hj ha0 ha2
  have hJ0 : 0 ≤ J := by
    rw [hj]
    exact mul_nonneg (div_nonneg ha0 hq.le) hD
  have hqJ : q * J = a * D := by
    rw [hj]
    calc q * (a / q * D) = (q / q) * (a * D) := by ring
      _ = a * D := by rw [div_self hq.ne', one_mul]
  have hL := ss_log_split hs hu hu' hJ0
  have hL0 : 0 ≤ Real.log (1 + J) := Real.log_nonneg (by linarith)
  have hH : H ≤ 5 / 2 * (2 * Real.log S + 1 / u / S + u * J / S) := by
    calc H ≤ d / 2 * Real.log (1 + J) := hh
      _ ≤ 5 / 2 * Real.log (1 + J) :=
        mul_le_mul_of_nonneg_right (by linarith) hL0
      _ ≤ 5 / 2 * (2 * Real.log S + 1 / u / S + u * J / S) :=
        mul_le_mul_of_nonneg_left hL (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hH hq.le
  have e1 : q * (5 / 2 * (2 * Real.log S + 1 / u / S + u * J / S))
      = 5 * (Real.log S * q) + 5 / 2 * (1 / S * (q / u))
        + 5 / 2 * (1 / S * (u * (q * J))) := by ring
  have e2 : 1 / S * (u * (a * D)) = a * (1 / S * (u * D)) := by ring
  have e3 : 10 * Real.log S * q + 10 / S * (q / u + u * D)
      = 10 * (Real.log S * q) + 10 * (1 / S * (q / u))
        + 10 * (1 / S * (u * D)) := by ring
  have hX : 0 ≤ Real.log S * q := mul_nonneg (Real.log_nonneg hs) hq.le
  have hS' : 0 ≤ 1 / S := (one_div_pos.mpr hS).le
  have hY : 0 ≤ 1 / S * (q / u) := mul_nonneg hS' (div_pos hq hu).le
  have hZ : 0 ≤ 1 / S * (u * D) := mul_nonneg hS' (mul_nonneg hu.le hD)
  have hW : a * (1 / S * (u * D)) ≤ 2 * (1 / S * (u * D)) :=
    mul_le_mul_of_nonneg_right ha2 hZ
  rw [e1, hqJ, e2] at hm
  rw [e3]
  linarith

end Landau
