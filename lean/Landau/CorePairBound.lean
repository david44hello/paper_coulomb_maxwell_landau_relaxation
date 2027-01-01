-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma weighted_pair_bound (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * a * a ≤ c * b * b - 2 * (c * a * (b - a)) := by
  calc
    c * a * a ≤ c * a * a + c * (b - a)^2 :=
      le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))
    _ = c * b * b - 2 * (c * a * (b - a)) := by ring

private lemma weighted_pair_integral {a b c : Field n}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hpos : ∀ x, 0 < c x) :
    (∫ x, c x * a x * a x ∂πN n) ≤
      (∫ x, c x * b x * b x ∂πN n) -
        2 * (∫ x, c x * a x * (b x - a x) ∂πN n) := by
  have haa : Integrable (fun x => c x * a x * a x) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded ((hc.mul ha).mul ha) 1)
  have hbb : Integrable (fun x => c x * b x * b x) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded ((hc.mul hb).mul hb) 1)
  have hab : Integrable (fun x => c x * a x * (b x - a x)) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded ((hc.mul ha).mul (hb.sub ha)) 1)
  rw [← integral_const_mul, ← integral_sub hbb (hab.const_mul (2 : ℝ))]
  apply integral_mono haa (hbb.sub (hab.const_mul (2 : ℝ)))
  intro x
  exact weighted_pair_bound (a x) (b x) (hpos x).le

private lemma along_sub_pair (Z : Gas n → Gas n) {f v : Field n}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) :
    along Z (v - f) = fun x => along Z v x - along Z f x := by
  funext x
  have hdv := ((hv.differentiable (by simp)) x).hasFDerivAt
  have hdf := ((hf.differentiable (by simp)) x).hasFDerivAt
  exact congrArg (fun L : Gas n →L[ℝ] ℝ => L (Z x)) (hdv.sub hdf).fderiv

theorem interaction_minorant {Y : Directions n} {w : Coeffs n} (hd : SquareData Y w)
    {f v : Field n} (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) :
    interaction Y w f f ≤ interaction Y w v v - 2 * interaction Y w f (v-f) := by
  unfold interaction
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hY : Continuous (Y i j k) := (hd.smooth i j k).continuous
  have hfa : Continuous (along (Y i j k) f) :=
    (hf.continuous_fderiv (by simp)).clm_apply hY
  have hva : Continuous (along (Y i j k) v) :=
    (hv.continuous_fderiv (by simp)).clm_apply hY
  rw [along_sub_pair (Y i j k) hf hv]
  exact weighted_pair_integral hfa hva (hd.weight i j).1.continuous (hd.weight i j).2

end ClosureForm

end Landau
