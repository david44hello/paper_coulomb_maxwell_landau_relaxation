-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathLimitScale

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem violates_bound (hb : β < -γ/2) {C B D : ℝ}
    (hc : 0 < C) (hB : 0 < B) (hd : 0 < D)
    (hn : ∀ᶠ R : ℝ in atTop, Normalized (sample R) ∧ 1/4 ≤ relativeH (sample R))
    (hdiss : ∀ R : ℝ, 2 ≤ R → nlD γ (sample R) ≤ ENNReal.ofReal (B*R^γ))
    (ht : ∀ R : ℝ, 2 ≤ R → ∀ L : ℝ, 0 < L → nlTail (sample R) L ≤ D*R^2/L) :
    ¬ NLPower γ β C := by
  intro hpower
  let A : ℝ := 1000 * (1 + D + C * D)
  have hCD : 0 < C * D := mul_pos hc hd
  have hA : 1000 ≤ A := by
    dsimp [A]
    linarith only [hd, hCD]
  have hApos : 0 < A := by
    linarith only [hA]
  have hA6 : D < 1 / 4 * (A / 6) := by
    dsimp [A]
    linarith only [hd, hCD]
  have hA42 : C * D < 1 / 8 * (A / 42) := by
    dsimp [A]
    linarith only [hd, hCD]
  have hsmall : ∀ᶠ R : ℝ in atTop,
      C * B * (A * R^2)^β * R^γ < 1 / 8 :=
    (exponent_limit (B := C * B) hApos hb).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨r, ⟨hnr, hhr⟩, hr, hfirst⟩ :=
    (hn.and ((eventually_ge_atTop (2 : ℝ)).and hsmall)).exists
  have hrpos : 0 < r := by
    linarith only [hr]
  have hrs : 1 ≤ r^2 := by
    nlinarith only [hr, sq_nonneg (r - 2)]
  have hrspos : 0 < r^2 := pow_pos hrpos 2
  have hL : 48 ≤ A * r^2 := by
    calc
      (48 : ℝ) ≤ A := by linarith only [hA]
      _ ≤ A * r^2 := le_mul_of_one_le_right hApos.le hrs
  have hL6 : 0 < A * r^2 / 6 := by positivity
  have hL42 : 0 < A * r^2 / 42 := by positivity
  have htail6 : nlTail (sample r) (A * r^2 / 6) < 1 / 4 := by
    refine lt_of_le_of_lt (ht r hr _ hL6) ?_
    apply (div_lt_iff₀ hL6).2
    linarith only [mul_lt_mul_of_pos_right hA6 hrspos]
  have htail42 : C * nlTail (sample r) (A * r^2 / 42) < 1 / 8 := by
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (ht r hr _ hL42) hc.le) ?_
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hL42).2
    linarith only [mul_lt_mul_of_pos_right hA42 hrspos]
  have hmain := hpower (sample r) hnr (B * r^γ) (by positivity)
    (hdiss r hr) (A * r^2) hL htail6
  have hfirst' : C * (A * r^2)^β * (B * r^γ) < 1 / 8 := by
    calc
      C * (A * r^2)^β * (B * r^γ) =
          C * B * (A * r^2)^β * r^γ := by ring
      _ < 1 / 8 := hfirst
  linarith only [hhr, hmain, hfirst', htail42]

end Bath

end Landau
