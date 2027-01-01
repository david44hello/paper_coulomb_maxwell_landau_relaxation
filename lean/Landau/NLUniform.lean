-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Comparison
public import Landau.NLMeasure
public import Landau.NLPowerTail

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma uniform_dissipation {x x₀ M A c δ : ℝ}
    (hc : 0 < c) (hd : 0 < δ) (hx : 0 ≤ x) (hxx : x ≤ x₀)
    (hm : 1 ≤ M) (hma : M ≤ A) :
    c * ((1 + x₀) * (A + 1)) ^ (-δ) * 1 * x ^ (1 + δ) ≤
      c * x * (min 1 x) ^ δ / M ^ δ := by
  have hx₀ : 0 ≤ x₀ := hx.trans hxx
  have hM : 0 < M := zero_lt_one.trans_le hm
  have hA : 0 < A := hM.trans_le hma
  let B := (1 + x₀) * (A + 1)
  have hB : 0 < B := by
    unfold B
    positivity
  change c * B ^ (-δ) * 1 * x ^ (1 + δ) ≤
    c * x * (min 1 x) ^ δ / M ^ δ
  rcases eq_or_lt_of_le hx with heq | hxp
  · subst x
    simp [Real.zero_rpow (show (1 : ℝ) + δ ≠ 0 by positivity)]
  have hmin : x ≤ (1 + x₀) * min 1 x := by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, mul_one]
      linarith
    · rw [min_eq_right h, add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hx₀ hx)
  have hbase : x * M ≤ B * min 1 x := by
    calc
      x * M ≤ ((1 + x₀) * min 1 x) * (A + 1) :=
        mul_le_mul hmin (by linarith) hM.le (hx.trans hmin)
      _ = B * min 1 x := by
        unfold B
        ring
  have hpow := Real.rpow_le_rpow (mul_nonneg hx hM.le) hbase hd.le
  rw [Real.mul_rpow hx hM.le,
    Real.mul_rpow hB.le (le_min zero_le_one hx)] at hpow
  rw [mul_one, Real.rpow_add hxp, Real.rpow_one, Real.rpow_neg hB.le]
  calc
    c * (B ^ δ)⁻¹ * (x * x ^ δ) = c * x * x ^ δ / B ^ δ := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ c * x * (min 1 x) ^ δ / M ^ δ := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hB δ)
        (Real.rpow_pos_of_pos hM δ)).2
      calc
        c * x * x ^ δ * M ^ δ = c * x * (x ^ δ * M ^ δ) := by ring
        _ ≤ c * x * (B ^ δ * (min 1 x) ^ δ) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le hx)
        _ = c * x * (min 1 x) ^ δ * B ^ δ := by ring

private lemma uniform_large_time {a c d B δ t : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hb : 0 < B)
    (hδ : 0 < δ) (ht : 1 ≤ t) :
    (a / (c * B ^ (-δ) * d * t)) ^ (1 / δ) * (1 + t) ^ (1 / δ) ≤
      (a * 2 / (c * d)) ^ (1 / δ) * B := by
  have htp : 0 < t := zero_lt_one.trans_le ht
  have hbp : 0 < B ^ δ := Real.rpow_pos_of_pos hb δ
  have hbase : a / (c * B ^ (-δ) * d * t) * (1 + t) ≤
      a * 2 / (c * d) * B ^ δ := by
    rw [Real.rpow_neg hb.le]
    calc
      a / (c * (B ^ δ)⁻¹ * d * t) * (1 + t) =
          (a / (c * d) * B ^ δ) * ((1 + t) / t) := by
            field_simp <;> ring
      _ ≤ (a / (c * d) * B ^ δ) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ htp).2
        linarith
      _ = a * 2 / (c * d) * B ^ δ := by ring
  have hleft : 0 ≤ a / (c * B ^ (-δ) * d * t) := by positivity
  have htime : 0 ≤ 1 + t := by positivity
  have hright : 0 ≤ a * 2 / (c * d) := by positivity
  have hpow := Real.rpow_le_rpow (mul_nonneg hleft htime) hbase
    (show 0 ≤ 1 / δ by positivity)
  rw [Real.mul_rpow hleft htime, Real.mul_rpow hright hbp.le,
    ← Real.rpow_mul hb.le,
    show δ * (1 / δ) = 1 by rw [one_div, mul_inv_cancel₀ hδ.ne'],
    Real.rpow_one] at hpow
  exact hpow

theorem nonlinear_uniform_decay {γ l : ℝ} (hγ : γ < 0) (hl : 2 < l)
    (hs : StaticNL γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, NLcurve γ f → ∀ A : ℝ, 0 ≤ A →
      (∀ s, 0 ≤ s → finiteMoment (f s) l ∧ nlMoment (f s) l ≤ A) →
      ∀ t, 0 ≤ t → relativeH (f t) ≤ C * (1+relativeH (f 0)) * (A+1) *
        (1+t)^(-((l-2)/|γ|)) := by
  let δ : ℝ := |γ| / (l - 2)
  have hg : 0 < |γ| := abs_pos.mpr hγ.ne
  have hd : 0 < δ := div_pos hg (sub_pos.mpr hl)
  have hexp : (l - 2) / |γ| = 1 / δ := by
    unfold δ
    rw [one_div, inv_div]
  obtain ⟨_, _, _, _, _, hpower, _⟩ := hs
  have hk : 1 < l / 2 := by linarith
  obtain ⟨c, hc, hstatic⟩ := hpower (l / 2) hk
  have htwo : 2 * (l / 2) = l := by ring
  have hden : 2 * (l / 2 - 1) = l - 2 := by ring
  rw [htwo, hden] at hstatic
  let K : ℝ := ((2 : ℝ) ^ (1 + 2 * δ) * 2 /
    (c * (2 ^ δ - 1))) ^ (1 / δ)
  let C : ℝ := max ((2 : ℝ) ^ (1 / δ)) K
  have hsmall : (2 : ℝ) ^ (1 / δ) ≤ C := le_max_left _ _
  have hlarge : K ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hsmall
  refine ⟨C, hC, ?_⟩
  intro f hf A hA hm t ht
  let Hf : ℝ → ℝ := fun s => relativeH (f s)
  let Df : ℝ → ℝ≥0∞ := fun s => nlD γ (f s)
  have hbal : Balance Hf Df :=
    ⟨fun s hs => relative_nonneg (hf.1 s hs), hf.2⟩
  have h0 : 0 ≤ Hf 0 := hbal.nonneg 0 le_rfl
  have hmax : ∀ s : ℝ, 0 ≤ s → Hf s ≤ Hf 0 := by
    intro s hs
    exact hbal.anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  let B : ℝ := (1 + Hf 0) * (A + 1)
  have hB : 0 < B :=
    mul_pos (show 0 < 1 + Hf 0 by linarith)
      (show 0 < A + 1 by linarith)
  have htime : 0 < (1 + t) ^ (1 / δ) := by positivity
  rw [hexp, mul_assoc C (1 + relativeH (f 0)) (A + 1)]
  change Hf t ≤ C * B * (1 + t) ^ (-(1 / δ))
  rw [Real.rpow_neg (show 0 ≤ 1 + t by positivity), ← div_eq_mul_inv]
  apply (le_div_iff₀ htime).2
  rcases le_total 1 t with htlarge | htsmall
  · have htp : 0 < t := zero_lt_one.trans_le htlarge
    have low : ∀ᵐ s ∂volume, 0 ≤ s →
        ENNReal.ofReal (c * B ^ (-δ) * 1 * Hf s ^ (1 + δ)) ≤ Df s := by
      refine Filter.Eventually.of_forall ?_
      intro s hs
      obtain ⟨hfin, hma⟩ := hm s hs
      have hfin' : finiteMoment (f s) (2 * (l / 2)) := by
        rw [htwo]
        exact hfin
      have hlower : 1 ≤ nlMoment (f s) l := by
        have h := nl_moment_lower (hf.1 s hs) hk hfin'
        rwa [htwo] at h
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (hstatic (f s) (hf.1 s hs) hfin)
      exact uniform_dissipation hc hd (hbal.nonneg s hs)
        (hmax s hs) hlower hma
    have hp := hbal.polynomial (κ := c * B ^ (-δ)) (δ := δ)
      (φ := fun _ => (1 : ℝ)) (by positivity) hd continuousOn_const
      (fun _ _ => zero_lt_one) low htp
    have hint : (∫ _s in (0 : ℝ)..t, (1 : ℝ)) = t := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hint] at hp
    have hgap : 0 < (2 : ℝ) ^ δ - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
    calc
      Hf t * (1 + t) ^ (1 / δ) ≤
          ((2 : ℝ) ^ (1 + 2 * δ) /
            (c * B ^ (-δ) * (2 ^ δ - 1) * t)) ^ (1 / δ) *
              (1 + t) ^ (1 / δ) :=
        mul_le_mul_of_nonneg_right hp htime.le
      _ ≤ K * B :=
        uniform_large_time (a := (2 : ℝ) ^ (1 + 2 * δ))
          (by positivity) hc hgap hB hd htlarge
      _ ≤ C * B := mul_le_mul_of_nonneg_right hlarge hB.le
  · have hinit : Hf 0 ≤ B := by
      calc
        Hf 0 ≤ 1 + Hf 0 := by linarith
        _ ≤ (1 + Hf 0) * (A + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
    have htbound : (1 + t) ^ (1 / δ) ≤ C := by
      apply le_trans _ hsmall
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc
      Hf t * (1 + t) ^ (1 / δ) ≤ B * C :=
        mul_le_mul ((hmax t ht).trans hinit) htbound htime.le hB.le
      _ = C * B := mul_comm _ _

end Landau
