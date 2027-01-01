-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Balance
public import Landau.PowerClock
public import Landau.ClockIntegral
public import Landau.ClockWeight
public import Landau.SlowDecay
public import Landau.LinearLaw
public import Landau.LogScalar

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Balance

variable {H : ℝ → ℝ} {D : ℝ → ℝ≥0∞}

/-- Lemma 5.1, arbitrary positive continuous weight. -/
theorem polynomial (h : Balance H D) {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ)
    {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ici 0)) (hp : ∀ s, 0 ≤ s → 0 < φ s)
    (low : ∀ᵐ s ∂volume, 0 ≤ s →
      ENNReal.ofReal (κ * φ s * H s ^ (1 + δ)) ≤ D s)
    {t : ℝ} (ht : 0 < t) :
    H t ≤ ((2 : ℝ) ^ (1 + 2*δ) /
      (κ * (2 ^ δ - 1) * (∫ s in (0 : ℝ)..t, φ s))) ^ (1 / δ) := by
  obtain ⟨con, pos⟩ := clock_properties hc hp ht
  exact power_clock (P := fun r => ∫ s in (0 : ℝ)..r, φ s) hk hd ht pos
    (by simp) con (fun s hs => h.nonneg s hs.1) (h.anti.mono Icc_subset_Ici_self)
    (fun _ _ ha hab _ => endpoints hk hd h.nonneg h.anti hc hp h.interval low ha hab)

/-- The explicit constant in Lemma 5.1. -/
def polyConstant (c δ : ℝ) :=
  max ((2 : ℝ)^((1-δ)/δ)) (((2 : ℝ)^(1+2*δ) * (1-δ) /
    (c * (2^δ - 1) * (1 - 2^(-(1-δ))))) ^ (1/δ))

theorem polyConstant_pos (c δ : ℝ) : 0 < polyConstant c δ :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) (le_max_left _ _)

/-- Lemma 5.1 for a moment growing linearly in time. -/
theorem poly_linear (h : Balance H D) {c δ B : ℝ} (hc : 0 < c) (hd : 0 < δ)
    (hd1 : δ < 1) (hb : 0 < B)
    (low : ∀ᵐ s ∂volume, 0 ≤ s →
      ENNReal.ofReal (c * B ^ (-δ) * (1+s)^(-δ) * H s ^ (1+δ)) ≤ D s)
    {t : ℝ} (ht : 0 ≤ t) :
    H t ≤ polyConstant c δ * (B + H 0) * (1+t)^(-((1-δ)/δ)) := by
  apply linear_growth_bound hc hd hd1 hb ht (h.nonneg _ ht)
    (h.anti (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht)
  intro ht'
  rw [← clock_power ht hd1]
  refine h.polynomial (φ := fun s => (1+s)^(-δ)) (by positivity) hd ?_ ?_ low ht'
  · apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    left
    exact (add_pos_of_pos_of_nonneg zero_lt_one (show 0 ≤ x from hx)).ne'
  · intro s hs
    exact Real.rpow_pos_of_pos (by linarith) _

/-- Exponential comparison on every interval up to a given terminal time. -/
theorem exponential (h : Balance H D) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (low : ∀ᵐ s ∂volume, 0 ≤ s → s ≤ t → ENNReal.ofReal (c * H s) ≤ D s) :
    H t ≤ exp (-(c*t)) * H 0 :=
  linear_law hc ht h.nonneg h.anti h.interval low

def logRate (q : ℝ) := (q+5)^(-q)

theorem logRate_bounds {q : ℝ} (hq : 0 < q) :
    0 < logRate q ∧ logRate q ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by linarith : 0 < q+5) _,
   Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ q+5) (neg_nonpos.mpr hq.le)⟩

/-- Freeze the logarithmic denominator on [0,t] at a trial terminal height. -/
theorem frozen_log (h : Balance H D) {q κ A t : ℝ}
    (hq : 0 < q) (hk : 0 < κ) (ht : 0 ≤ t) (ha : 0 < A) (h0 : H 0 ≤ A)
    (B : ℝ → ℝ) (hb : ∀ s, 0 ≤ s → s ≤ t → 0 ≤ B s ∧ B s ≤ A * (1 + κ*t))
    (low : ∀ᵐ s ∂volume, 0 ≤ s → 0 < H s →
       ENNReal.ofReal (κ * H s * (log (exp 1 + B s / H s)) ^ (-q)) ≤ D s) :
    H t ≤ exp 1 * A * exp (-(logRate q * (κ*t)^(1/(q+1)))) := by
  let x := (κ*t)^(1/(q+1))
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  obtain ⟨hr, hr1⟩ := logRate_bounds hq
  have hrt := mul_le_mul_of_nonneg_right hr1 hx0
  have hx' : x ^ (q+1) = κ*t := by
    unfold x
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_one]
  have hu : H t ≤ A := (h.anti (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht).trans h0
  change H t ≤ exp 1 * A * exp (-(logRate q * x))
  have he : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  rcases le_or_gt x 1 with hx | hx
  · refine hu.trans ?_
    rw [mul_comm (exp 1), mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right ha.le (Real.one_le_exp_iff.mpr (by linarith))
  have ha' : A ≤ exp 1 * A := le_mul_of_one_le_left ha.le he
  rcases le_or_gt (H t) (A * exp (-x)) with htiny | hlarge
  · apply htiny.trans
    exact mul_le_mul ha' (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)
  have hdec : H t ≤ exp (-(κ * (((q+5)*x)^(-q)) * t)) * H 0 := by
    apply h.exponential (by positivity) ht
    filter_upwards [low] with s hs hs0 hst
    have hsh : A * exp (-x) < H s :=
      hlarge.trans_le (h.anti hs0 ht hst)
    have hsp : 0 < H s := (mul_pos ha (Real.exp_pos _)).trans hsh
    obtain ⟨hb0,hb1⟩ := hb s hs0 hst
    have hp : 0 < log (exp 1 + B s / H s) :=
      Real.log_pos (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one)
        (div_nonneg hb0 hsp.le))
    have hlog := log_threshold hq hx.le ha hb0 (by rw [hx']; exact hb1) hsh
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hs hs0 hsp)
    rw [mul_right_comm κ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp hlog (neg_nonpos.mpr hq.le)) (by positivity)
  rw [log_rate hq hx.le hk ht rfl, mul_comm] at hdec
  exact hdec.trans (mul_le_mul_of_nonneg_right (h0.trans ha') (Real.exp_pos _).le)

/-- Lemma 5.2(a), with constants exp(1) and (q+5)^(-q). -/
theorem stretched (h : Balance H D) {q κ B : ℝ} (hq : 0 < q) (hk : 0 < κ) (hb : 1 ≤ B)
    (low : ∀ᵐ s ∂volume, 0 ≤ s → 0 < H s →
      ENNReal.ofReal (κ * H s * (log (exp 1 + B / H s)) ^ (-q)) ≤ D s)
    {t : ℝ} (ht : 0 ≤ t) :
    H t ≤ exp 1 * (B + H 0) * exp (-(logRate q * (κ*t)^(1/(q+1)))) := by
  have h0 := h.nonneg 0 le_rfl
  refine h.frozen_log hq hk ht (by linarith) (by linarith) (fun _ => B) ?_ low
  intro s _ _
  exact ⟨by linarith, (le_add_of_nonneg_right h0).trans
    (le_mul_of_one_le_right (by linarith) (by nlinarith))⟩

/-- Lemma 5.2(b), with the same constants as the fixed weight case. -/
theorem stretched_linear (h : Balance H D) {q κ B : ℝ}
    (hq : 0 < q) (hk : 0 < κ) (hb : 1 ≤ B)
    (low : ∀ᵐ s ∂volume, 0 ≤ s → 0 < H s →
      ENNReal.ofReal (κ * H s * (log (exp 1 + B*(1+s) / H s)) ^ (-q)) ≤ D s)
    {t : ℝ} (ht : 0 ≤ t) :
    H t ≤ exp 1 * (B * (1+κ⁻¹) + H 0) * exp (-(logRate q * (κ*t)^(1/(q+1)))) := by
  have h0 := h.nonneg 0 le_rfl
  have hb' : 0 < B := by linarith
  refine h.frozen_log hq hk ht (by positivity) (le_add_of_nonneg_left (by positivity))
    (fun s => B*(1+s)) ?_ low
  intro s hs hst
  refine ⟨by positivity, ?_⟩
  calc
    B * (1+s) ≤ B * ((1 + κ⁻¹) * (1 + κ*t)) := by
      apply mul_le_mul_of_nonneg_left _ hb'.le
      rw [add_mul, one_mul, mul_add κ⁻¹, ← mul_assoc κ⁻¹, inv_mul_cancel₀ hk.ne']
      nlinarith [inv_pos.mpr hk]
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_right h0

end Balance

end Landau
