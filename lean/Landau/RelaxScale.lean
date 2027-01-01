-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

/-- The relaxed form of the zero function vanishes: use the constant sequence. -/
private lemma relaxed_zero (pre : PreEnergy q) :
    relaxedForm q (0 : Field n) = 0 := by
  have hq : q (0 : Field n) = 0 := by
    have hs := pre.scale (fun _ => 1) contDiff_const 0
    rw [zero_smul, pre.constants, mul_zero] at hs
    exact hs
  have hlim : Tendsto (fun _ : ℕ => eLpNorm ((0 : Field n) - 0) 2 (πN n)) atTop (𝓝 0) := by
    have he : eLpNorm ((0 : Field n) - 0) 2 (πN n) = 0 := by
      rw [sub_self]
      exact eLpNorm_zero
    rw [he]
    exact tendsto_const_nhds
  have hsmooth : ContDiff ℝ ∞ (0 : Field n) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Gas n => (0 : ℝ)))
  have hval : liminf (fun _ : ℕ => q (0 : Field n)) atTop = 0 := by
    rw [hq]
    exact liminf_const 0
  refine le_antisymm ?_ (by simp)
  unfold relaxedForm
  exact iInf_le_of_le ⟨fun _ => 0, fun _ => hsmooth, hlim⟩ hval.le

/-- Scaling an approximating sequence keeps it approximating. -/
private lemma scaled_limit {u : ℕ → Field n} {f : Field n} (a : ℝ)
    (hu : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (a • u k - a • f) 2 (πN n)) atTop (𝓝 0) := by
  have he : (fun k => eLpNorm (a • u k - a • f) 2 (πN n)) =
      fun k => ‖a‖ₑ * eLpNorm (u k - f) 2 (πN n) := by
    funext k
    have hs : a • u k - a • f = a • (u k - f) := (smul_sub a (u k) f).symm
    rw [hs]
    exact eLpNorm_const_smul a (u k - f) 2 (πN n)
  have ht := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hu (Or.inr enorm_ne_top)
  rw [mul_zero] at ht
  rw [he]
  exact ht

/-- One inequality, for every nonzero factor and every function. -/
private lemma relaxed_scale_le (pre : PreEnergy q) (f : Field n) {a : ℝ} (ha : a ≠ 0) :
    relaxedForm q (a • f) ≤ ENNReal.ofReal (a^2) * relaxedForm q f := by
  have hpos : ENNReal.ofReal (a^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  unfold relaxedForm
  rw [ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
  refine le_iInf fun u => ?_
  have hval : liminf (fun k => q (a • u.val k)) atTop =
      ENNReal.ofReal (a^2) * liminf (fun k => q (u.val k)) atTop := by
    have he : (fun k => q (a • u.val k)) =
        fun k => ENNReal.ofReal (a^2) * q (u.val k) :=
      funext fun k => pre.scale (u.val k) (u.property.1 k) a
    rw [he]
    exact ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top
  exact iInf_le_of_le
    ⟨fun k => a • u.val k, fun k => (u.property.1 k).const_smul a,
      scaled_limit a u.property.2⟩ hval.le

theorem homogeneous (pre : PreEnergy q) (recov : Recovery q)
    (f : Field n) (hf : MemLp f 2 (πN n)) (a : ℝ) :
    relaxedForm q (a • f) = ENNReal.ofReal (a^2) * relaxedForm q f := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, relaxed_zero pre]
    simp
  · refine le_antisymm (relaxed_scale_le pre f ha) ?_
    have hinv := relaxed_scale_le pre (a • f) (inv_ne_zero ha)
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hinv
    have hone : a^2 * (a⁻¹)^2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
    calc ENNReal.ofReal (a^2) * relaxedForm q f
        ≤ ENNReal.ofReal (a^2) *
            (ENNReal.ofReal ((a⁻¹)^2) * relaxedForm q (a • f)) :=
          mul_le_mul' le_rfl hinv
      _ = relaxedForm q (a • f) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a), hone,
            ENNReal.ofReal_one, one_mul]

end ClosureForm

end Landau
