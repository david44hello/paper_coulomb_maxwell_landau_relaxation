-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRawNorm
public import Landau.PeelRawCost
public import Landau.PeelZero
public import Landau.LimitForm
public import Landau.Closure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma seven_production_le {z : Field 5} (hz : ContDiff ℝ ∞ z)
    (hz0 : ∀ x, 0 ≤ z x) :
    production 0 (squareData z) ≤ cost 0 (rotation z) := by
  have hroot : (fun x => √(squareData z x)) = z := by
    funext x
    exact Real.sqrt_sq (hz0 x)
  unfold production
  rw [hroot]
  exact iInf_le (fun g : {G : Flux 5 // InGraph z G} => cost 0 g.val)
    ⟨rotation z, smooth_in_graph hz⟩

private lemma seven_entropy_real {F : Field 5} (hf : FiniteH (πN 5) F)
    {b : ℝ} (hb : 0 ≤ b) (hle : 7 * entropy F ≤ ENNReal.ofReal b) :
    H (πN 5) F ≤ b := by
  have hcount : Count 5 = 7 := by norm_num [Count]
  have hseven : (7 : ℝ≥0∞) = ENNReal.ofReal (7 : ℝ) := by norm_num
  have heq : 7 * entropy F = ENNReal.ofReal (H (πN 5) F) := by
    rw [entropy, if_pos hf, Landau.h, hcount, hseven,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7)]
    congr 1
    ring
  rw [heq] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hle

private lemma seven_log_bound {e : ℝ} (he : 6 ≤ e)
    (hγ : -4 ≤ γ) (hg : γ ≤ 0) :
    |γ| * 39 / 2 * log (2*e+1) + 1860 + 39 * log 2 ≤ 500 * e := by
  have he0 : 0 < e := by linarith only [he]
  have hcoef : |γ| * 39 / 2 ≤ 78 := by
    rw [abs_of_nonpos hg]
    linarith only [hγ]
  have hlog : log (2*e+1) ≤ 2*e := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*e+1)]
  have hlog2 : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hprod : |γ| * 39 / 2 * log (2*e+1) ≤ 78 * (2*e) := by
    calc
      _ ≤ |γ| * 39 / 2 * (2*e) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 78 * (2*e) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
  linarith only [he, hprod, hlog2]

private lemma seven_mass_bound {m s q e : ℝ} (hm : 0 < m)
    (hs : 0 ≤ s) (hq : 0 ≤ q) :
    m * (39 * (s * (2 / 42 * q / m)) + 500 * e) ≤
      2 * s * q + 500 * e * m := by
  calc
    _ = 39 * (2 / 42) * (s * q) + 500 * e * m := by
      field_simp <;> ring
    _ ≤ 2 * (s * q) + 500 * e * m :=
      add_le_add
        (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hs hq))
        le_rfl
    _ = 2 * s * q + 500 * e * m := by ring

theorem raw_seven (hs : Seven 39 1860) {e : ℝ} (he : 6 ≤ e)
    (hγ : -4 ≤ γ) (hg : γ ≤ 0) {w : Field 5}
    (hu : ContDiff ℝ ∞ w) (hp : ∀ x, 0 ≤ w x) :
    rawH (squareData w) ≤ 2 * (2*e)^(-(|γ|/2)) * sqCost w +
      500 * e * (∫ y, w y ^ 2 ∂πN 5) := by
  let m : ℝ := ∫ y, w y ^ 2 ∂πN 5
  let s : ℝ := (2*e)^(-(|γ|/2))
  have hm : (∫ y, w y ^ 2 ∂πN 5) = m := rfl
  have hm0 : 0 ≤ m := by
    exact integral_nonneg (fun y => sq_nonneg (w y))
  have he0 : 0 < e := by linarith only [he]
  have hs0 : 0 ≤ s := by
    dsimp only [s]
    exact Real.rpow_nonneg (by positivity) _
  change rawH (squareData w) ≤ 2 * s * sqCost w + 500 * e * m
  rcases eq_or_lt_of_le hm0 with hzero | hmpos
  · rw [rawH_zero hu.continuous (hm.trans hzero.symm), ← hzero,
      mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hs0) (sqCost_nonneg w)
  · let z : Field 5 := fun y => (√m)⁻¹ * w y
    obtain ⟨hz, hz0, hden, hfin, hraw⟩ := raw_normalized w hu hp hm hmpos
    obtain ⟨hsq, hcost⟩ := sq_cost_factor w hu hmpos
    have h42 : Count 5 * (Count 5 - 1) = 42 := by norm_num [Count]
    rw [h42] at hcost
    have hprod : production 0 (squareData z) ≤
        ENNReal.ofReal (2 / 42 * sqCost w / m) :=
      (seven_production_le hz hz0).trans (le_of_eq hcost)
    let d : ℝ := s * (2 / 42 * sqCost w / m)
    have hd : 0 ≤ d :=
      mul_nonneg hs0 (div_nonneg (mul_nonneg (by norm_num) hsq) hmpos.le)
    have hpd : ENNReal.ofReal s * production 0 (squareData z) ≤
        ENNReal.ofReal d := by
      dsimp only [d]
      rw [ENNReal.ofReal_mul hs0]
      exact mul_le_mul_of_nonneg_left hprod bot_le
    have hscaled := scaled_seven (γ := γ) (by norm_num : (0 : ℝ) < 39)
      hs (squareData z) hden he0 hd hpd
    have hb : H (πN 5) (squareData z) ≤ 39 * d + 500 * e := by
      apply seven_entropy_real hfin (by positivity)
      refine hscaled.trans (ENNReal.ofReal_le_ofReal ?_)
      linarith only [seven_log_bound he hγ hg]
    rw [hraw]
    calc
      m * H (πN 5) (squareData z) ≤ m * (39 * d + 500 * e) :=
        mul_le_mul_of_nonneg_left hb hmpos.le
      _ ≤ 2 * s * sqCost w + 500 * e * m :=
        seven_mass_bound hmpos hs0 hsq

end Peel

end Landau
