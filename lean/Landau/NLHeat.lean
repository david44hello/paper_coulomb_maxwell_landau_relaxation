-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell
public import Landau.Comparison
public import Landau.PowerPoint

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem nl_exp_argument {b m x x₀ A B s : ℝ}
    (hb : 1 ≤ b) (hm : 1 ≤ m) (hx : 0 < x) (hxx : x ≤ x₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s) (hmt : m ≤ A + B * s) :
    1 ≤ b * m / min 1 x ∧
      b * m / min 1 x ≤ b * (1 + x₀) * (A + B + 1) * (1 + s) / x := by
  have hp : 0 < min 1 x := lt_min zero_lt_one hx
  have hb₀ : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hx₀ : 0 ≤ x₀ := hx.le.trans hxx
  have hmin : x ≤ (1 + x₀) * min 1 x := by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, mul_one]
      linarith
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg hx₀ hx.le]
  have hm' : m ≤ (A + B + 1) * (1 + s) := by
    apply hmt.trans
    nlinarith only [hB, hs, mul_nonneg hA hs]
  constructor
  · apply (le_div_iff₀ hp).2
    rw [one_mul]
    exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le hb hm)
  · apply (div_le_div_iff₀ hp hx).2
    calc
      b * m * x ≤ b * ((A + B + 1) * (1 + s)) * ((1 + x₀) * min 1 x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm' hb₀.le) hmin hx.le (by positivity)
      _ = b * (1 + x₀) * (A + B + 1) * (1 + s) * min 1 x := by ring

private theorem nl_exp_log_bound {u v a q c x : ℝ}
    (hu : 1 ≤ u) (huv : u ≤ v) (ha : 0 < a) (hq : 0 < q)
    (hc : 0 < c) (hx : 0 < x) :
    c / (1 + 2 / a) ^ q * x * (log (exp 1 + v)) ^ (-q) ≤
      c * x / (1 + 2 / a * log u) ^ q := by
  have hu₀ : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv : 0 < v := hu₀.trans_le huv
  have hlog₁ : 1 ≤ log (exp 1 + v) := by
    calc
      (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log (exp 1 + v) :=
        Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hv.le)
  have hlog : log u ≤ log (exp 1 + v) :=
    Real.log_le_log hu₀ (huv.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
  have hL : 0 < log (exp 1 + v) := lt_of_lt_of_le zero_lt_one hlog₁
  have harg : 0 < 1 + 2 / a * log u := by
    have hlu := Real.log_nonneg hu
    positivity
  have hd : 1 + 2 / a * log u ≤ (1 + 2 / a) * log (exp 1 + v) := by
    rw [add_mul, one_mul]
    exact add_le_add hlog₁ (mul_le_mul_of_nonneg_left hlog (by positivity))
  calc
    c / (1 + 2 / a) ^ q * x * (log (exp 1 + v)) ^ (-q) =
        c * x / ((1 + 2 / a) * log (exp 1 + v)) ^ q := by
      rw [Real.rpow_neg hL.le,
        Real.mul_rpow (show 0 ≤ 1 + 2 / a by positivity) hL.le]
      have h₁ : 0 < (1 + 2 / a) ^ q := by positivity
      have h₂ : 0 < (log (exp 1 + v)) ^ q := by positivity
      field_simp <;> ring
    _ ≤ c * x / (1 + 2 / a * log u) ^ q :=
      div_le_div_of_nonneg_left (mul_nonneg hc.le hx.le)
        (Real.rpow_pos_of_pos harg _) (Real.rpow_le_rpow harg.le hd hq.le)

private theorem nl_exp_prefactor {b k x A B : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    b * (1 + x) * (A + B + 1) * (1 + k⁻¹) + x ≤
      (b * (1 + k⁻¹) + 1) * (1 + x) * (A + B + 1) := by
  have hx' : x ≤ (1 + x) * (A + B + 1) := by
    nlinarith only [hA, hB, mul_nonneg hx hA, mul_nonneg hx hB]
  calc
    b * (1 + x) * (A + B + 1) * (1 + k⁻¹) + x ≤
        b * (1 + x) * (A + B + 1) * (1 + k⁻¹) + (1 + x) * (A + B + 1) :=
      add_le_add le_rfl hx'
    _ = (b * (1 + k⁻¹) + 1) * (1 + x) * (A + B + 1) := by ring

theorem nonlinear_exp_decay {γ a β : ℝ} (hγ : γ < 0)
    (ha : 0 < a) (hb : 0 < β) (hb' : β ≤ 2)
    (hs : StaticNL γ)
    (hpos : ∀ f, Normalized f → 0 ≤ relativeH f)
    (hlow : ∀ f, Normalized f → finiteExp f β a → 1 ≤ nlExp f β a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → V → ℝ), NLcurve γ f →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ s, 0 ≤ s → finiteExp (f s) β a ∧ nlExp (f s) β a ≤ A+B*s) →
      ∀ t, 0 ≤ t → relativeH (f t) ≤ C * (1+relativeH (f 0)) * (A+B+1) *
        exp (-(c * (1+t)^(β/(β+|γ|)))) := by
  obtain ⟨_, c₀, _, hc₀, _, _, hexp⟩ := hs
  obtain ⟨B₀, hB₀, hstatic⟩ := hexp β a hb hb' ha
  have hB₀pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀
  have habs : 0 < |γ| := abs_pos.mpr (ne_of_lt hγ)
  let q := |γ| / β
  have hq : 0 < q := div_pos habs hb
  let κ := c₀ / (1 + 2 / a) ^ q
  have hk : 0 < κ := by
    dsimp only [κ]
    positivity
  let p := 1 / (q + 1)
  have hp : 0 < p := by
    dsimp only [p]
    positivity
  have hp_eq : β / (β + |γ|) = p := by
    have he : β + |γ| = (q + 1) * β := by
      change β + |γ| = (|γ| / β + 1) * β
      rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul, add_comm]
    apply (div_eq_iff (by positivity : β + |γ| ≠ 0)).2
    rw [he, ← mul_assoc]
    change β = (1 / (q + 1) * (q + 1)) * β
    rw [div_mul_cancel₀ _ (by positivity : q + 1 ≠ 0), one_mul]
  let r := κ ^ p * Balance.logRate q
  have hr : 0 < r :=
    mul_pos (Real.rpow_pos_of_pos hk p) (Balance.logRate_bounds hq).1
  obtain ⟨C₁, hC₁, hstationary⟩ := stationary_exponential hp hr
  refine ⟨exp 1 * (B₀ * (1 + κ⁻¹) + 1) * C₁, r / (2 : ℝ) ^ p,
    by positivity, by positivity, ?_⟩
  intro f hf A B hA hB hfin t ht
  let H : ℝ → ℝ := fun s => relativeH (f s)
  let D : ℝ → ℝ≥0∞ := fun s => nlD γ (f s)
  have hbal : Balance H D :=
    ⟨fun s hs' => hpos (f s) (hf.1 s hs'), hf.2⟩
  have h₀ : 0 ≤ H 0 := hbal.nonneg 0 le_rfl
  let T := B₀ * (1 + H 0) * (A + B + 1)
  have hT : 1 ≤ T := by
    dsimp only [T]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB₀ (by linarith only [h₀]))
      (by linarith only [hA, hB])
  have low : ∀ᵐ s ∂volume, 0 ≤ s → 0 < H s →
      ENNReal.ofReal (κ * H s * (log (exp 1 + T * (1 + s) / H s)) ^ (-q)) ≤ D s := by
    refine Filter.Eventually.of_forall ?_
    intro s hs' hHs
    obtain ⟨hfinite, hm⟩ := hfin s hs'
    have hn := hf.1 s hs'
    have hm₁ := hlow (f s) hn hfinite
    have hHs₀ : H s ≤ H 0 :=
      hbal.anti (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show s ∈ Ici (0 : ℝ) from hs') hs'
    obtain ⟨hu, huv⟩ := nl_exp_argument hB₀ hm₁ hHs hHs₀ hA hB hs' hm
    exact (ENNReal.ofReal_le_ofReal
      (nl_exp_log_bound hu huv ha hq hc₀ hHs)).trans
        (hstatic (f s) hn hfinite hHs)
  have hdec := hbal.stretched_linear hq hk hT low ht
  have htime : Balance.logRate q * (κ * t) ^ (1 / (q + 1)) = r * t ^ p := by
    change Balance.logRate q * (κ * t) ^ p = (κ ^ p * Balance.logRate q) * t ^ p
    rw [Real.mul_rpow hk.le ht]
    ring
  rw [htime] at hdec
  have hfac : T * (1 + κ⁻¹) + H 0 ≤
      (B₀ * (1 + κ⁻¹) + 1) * (1 + H 0) * (A + B + 1) :=
    nl_exp_prefactor (b := B₀) (k := κ) h₀ hA hB
  rw [hp_eq]
  change H t ≤ exp 1 * (B₀ * (1 + κ⁻¹) + 1) * C₁ * (1 + H 0) *
    (A + B + 1) * exp (-(r / (2 : ℝ) ^ p * (1 + t) ^ p))
  calc
    H t ≤ exp 1 * (T * (1 + κ⁻¹) + H 0) * exp (-(r * t ^ p)) := hdec
    _ ≤ exp 1 * ((B₀ * (1 + κ⁻¹) + 1) * (1 + H 0) * (A + B + 1)) *
        (C₁ * exp (-(r / (2 : ℝ) ^ p * (1 + t) ^ p))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le)
        (hstationary t ht) (Real.exp_pos _).le (by positivity)
    _ = exp 1 * (B₀ * (1 + κ⁻¹) + 1) * C₁ * (1 + H 0) *
        (A + B + 1) * exp (-(r / (2 : ℝ) ^ p * (1 + t) ^ p)) := by ring

end Landau
