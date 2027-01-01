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

private lemma cancel_two {a b : ℝ≥0∞} (h : 2 * a ≤ 2 * b) : a ≤ b := by
  have cancel : ∀ c : ℝ≥0∞, (2 : ℝ≥0∞)⁻¹ * (2 * c) = c := fun c => by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  calc a = (2 : ℝ≥0∞)⁻¹ * (2 * a) := (cancel a).symm
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * b) := by gcongr
    _ = b := cancel b

private lemma ofReal_two_sq : ENNReal.ofReal ((2 : ℝ)^2) = 4 := by
  rw [show ((2 : ℝ)^2) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
  norm_num

theorem parallelogram (Q : Field n → ℝ≥0∞) (upper : ParaUpper Q)
    (hs : ∀ f, MemLp f 2 (πN n) → ∀ a : ℝ, Q (a • f) = ENNReal.ofReal (a^2) * Q f)
    (f g : Field n) (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    Q (f+g) + Q (f-g) = 2 * Q f + 2 * Q g := by
  have sum_eq : (f + g) + (f - g) = (2 : ℝ) • f := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have diff_eq : (f + g) - (f - g) = (2 : ℝ) • g := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have rev := upper (f + g) (f - g) (hf.add hg) (hf.sub hg)
  rw [sum_eq, diff_eq, hs f hf 2, hs g hg 2, ofReal_two_sq] at rev
  refine le_antisymm (upper f g hf hg) (cancel_two ?_)
  calc 2 * (2 * Q f + 2 * Q g) = 4 * Q f + 4 * Q g := by ring
    _ ≤ 2 * Q (f+g) + 2 * Q (f-g) := rev
    _ = 2 * (Q (f+g) + Q (f-g)) := by ring

end ClosureForm

end Landau
