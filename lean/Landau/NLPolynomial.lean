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

theorem nonlinear_power_decay {γ l : ℝ} (hγ : γ < 0) (hl : 2+|γ| < l)
    (hs : StaticNL γ) (hpos : ∀ f, Normalized f → 0 ≤ relativeH f)
    (hlow : ∀ f, Normalized f → finiteMoment f l → 1 ≤ nlMoment f l) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, NLcurve γ f → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ s, 0 ≤ s → finiteMoment (f s) l ∧ nlMoment (f s) l ≤ A+B*s) →
      ∀ t, 0 ≤ t → relativeH (f t) ≤ C * (1+relativeH (f 0)) * (A+B+1) *
        (1+t)^(-((l-2-|γ|)/|γ|)) := by
  have hg : 0 < |γ| := abs_pos.mpr (ne_of_lt hγ)
  have hl2 : 0 < l - 2 := by linarith
  let δ : ℝ := |γ| / (l - 2)
  have hd : 0 < δ := div_pos hg hl2
  have hd1 : δ < 1 := by
    dsimp [δ]
    exact (div_lt_one hl2).2 (by linarith)
  have hexp : (1 - δ) / δ = (l - 2 - |γ|) / |γ| := by
    dsimp [δ]
    field_simp <;> ring
  obtain ⟨_, _, _, _, _, hpoly, _⟩ := hs
  obtain ⟨ck, hck, hstatic⟩ := hpoly (l / 2) (by linarith)
  rw [show 2 * (l / 2) = l by ring,
      show 2 * (l / 2 - 1) = l - 2 by ring] at hstatic
  have hC := Balance.polyConstant_pos ck δ
  refine ⟨2 * Balance.polyConstant ck δ, mul_pos (by norm_num) hC, ?_⟩
  intro f hf A B hA hB hm t ht
  have hbal : Balance (fun s => relativeH (f s)) (fun s => nlD γ (f s)) :=
    ⟨fun s hs0 => hpos (f s) (hf.1 s hs0), hf.2⟩
  have h0 : 0 ≤ relativeH (f 0) := hbal.nonneg 0 le_rfl
  have hAB : 0 < A + B + 1 := by positivity
  have hscale : 0 < (1 + relativeH (f 0)) * (A + B + 1) :=
    mul_pos (by linarith) hAB
  have low : ∀ᵐ s : ℝ ∂volume, 0 ≤ s →
      ENNReal.ofReal (ck * ((1 + relativeH (f 0)) * (A + B + 1)) ^ (-δ) *
        (1 + s) ^ (-δ) * relativeH (f s) ^ (1 + δ)) ≤ nlD γ (f s) := by
    refine Filter.Eventually.of_forall ?_
    intro s hs0
    obtain ⟨hfin, hms⟩ := hm s hs0
    have hn : Normalized (f s) := hf.1 s hs0
    have hmp : 0 < nlMoment (f s) l :=
      lt_of_lt_of_le zero_lt_one (hlow (f s) hn hfin)
    have hle : relativeH (f s) ≤ relativeH (f 0) :=
      hbal.anti (show (0 : ℝ) ∈ Ici 0 from le_rfl)
        (show s ∈ Ici 0 from hs0) hs0
    have hmt : nlMoment (f s) l ≤ (A + B + 1) * (1 + s) := by
      nlinarith [mul_nonneg hA hs0]
    have hnorm := polynomial_normalization hd hck (hpos (f s) hn)
      hmp h0 hAB hle hs0 hmt
    exact (ENNReal.ofReal_le_ofReal hnorm).trans (hstatic (f s) hn hfin)
  have hdec := hbal.poly_linear hck hd hd1 hscale low ht
  have hsum : (1 + relativeH (f 0)) * (A + B + 1) + relativeH (f 0) ≤
      2 * ((1 + relativeH (f 0)) * (A + B + 1)) := by
    nlinarith [mul_nonneg h0 hA, mul_nonneg h0 hB]
  rw [← hexp]
  refine hdec.trans ?_
  calc
    _ ≤ Balance.polyConstant ck δ *
        (2 * ((1 + relativeH (f 0)) * (A + B + 1))) *
        (1 + t) ^ (-((1 - δ) / δ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC.le)
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by ring

end Landau
