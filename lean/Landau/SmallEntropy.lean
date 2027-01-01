-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LogScale
public import Landau.LogTangent
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem distance_le_two {F : Ω → ℝ} (hf : Density μ F)
    (hi : Integrable (distanceSquare F) μ) :
    (∫ x, distanceSquare F x ∂μ) ≤ 2 := by
  have hu := density_integrable hf
  have hb : distanceSquare F ≤ᵐ[μ] (fun x => F x + 1) := by
    filter_upwards [hf.nonneg] with x hx
    unfold distanceSquare
    nlinarith [Real.sqrt_nonneg (F x),Real.sq_sqrt hx]
  have ht := integral_mono_ae hi (hu.add (integrable_const _)) hb
  simp only [Pi.add_apply] at ht
  rw [integral_add hu (integrable_const _),hf.mass,integral_const] at ht
  norm_num at ht
  exact ht

/-- Entropy cost of the first conditional density. The Sobolev input is
written after raising the estimate to the power d/(d−2). -/
theorem small_entropy {F : Ω → ℝ} (hf : Density μ F)
    {d J u : ℝ} (hd : 4 ≤ d) (hj : 0 ≤ J) (hu : 0 < u) (hu' : u ≤ 1)
    (hi : Integrable (distanceSquare F) μ)
    (he : Integrable (fun x => eta (F x)) μ)
    (hp : Integrable (fun x => distanceSquare F x ^ (d/(d-2))) μ)
    (hs : (∫ x, distanceSquare F x ^ (d/(d-2)) ∂μ) ≤
      ((∫ x, distanceSquare F x ∂μ) + J) ^ (d/(d-2))) :
    (∫ x, eta (F x) ∂μ) / d ≤ 7 * (∫ x, distanceSquare F x ∂μ) / u + 2*u*J := by
  let a := ∫ x, distanceSquare F x ∂μ
  let p := d/(d-2)
  have h0 : 0 ≤ᵐ[μ] distanceSquare F := Eventually.of_forall fun _ => sq_nonneg _
  have ha : 0 ≤ a := integral_nonneg_of_ae h0
  rcases ha.eq_or_lt with hz | ha
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae h0 hi).mp hz.symm
    have eq : (fun x => eta (F x)) =ᵐ[μ] 0 := by
      filter_upwards [hzero,hf.nonneg] with x hx hn
      change (√(F x)-1)^2 = 0 at hx
      have h1 : √(F x) = 1 := by nlinarith
      have h2 : F x = 1 := by nlinarith [Real.sq_sqrt hn]
      simp [eta,h2]
    rw [integral_congr_ae eq]
    simp only [Pi.zero_apply,integral_zero,zero_div]
    rw [show (∫ x, distanceSquare F x ∂μ) = 0 from hz.symm]
    positivity
  have hd' : 0 < d-2 := by linarith
  have hp' : 1 < p := by unfold p; rw [lt_div_iff₀ hd']; linarith
  have hp1 : 0 < p-1 := by linarith
  obtain ⟨B,hB,hpow,hscale⟩ := sobolev_log_scale hd ha (distance_le_two hf hi) hj
  have hB' : 0 < B := by linarith
  have hpt : (fun x => eta (F x)) ≤ᵐ[μ] fun x =>
      (11 + 4/(p-1)*log B) * distanceSquare F x +
        4/(p-1)/B * distanceSquare F x ^ p := by
    filter_upwards [hf.nonneg] with x hx
    exact log_tangent hx hp' hB
  have h := integral_mono_ae he
    ((hi.const_mul _).add (hp.const_mul _)) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul] at h
  apply entropy_small_u ha hj hu hu'
  rw [div_le_iff₀ (by linarith : 0 < d), mul_comm _ d]
  exact h.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hs.trans hpow) (by positivity))).trans hscale)

end Landau
