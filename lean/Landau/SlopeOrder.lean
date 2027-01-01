-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

private lemma slope_inner_eq {a b : Field n}
    (ha : MemLp a 2 (πN n)) (hb : MemLp b 2 (πN n)) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x ∂πN n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  simp only [hx, hy, Real.inner_apply]
  <;> ring

theorem weak_pair_bound (hs : Generated Q S) (hg : MemLp g 2 (πN n))
    (hu : MemLp u 2 (πN n)) (ht : 0 ≤ t) :
    |scalar S g u t - pairing g u| ≤ tnorm (S t g - g) * tnorm u := by
  have hsg : MemLp (S t g) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) t ht g hg).1
  have hd : MemLp (S t g - g) 2 (πN n) := hsg.sub hg
  have hi : Integrable (fun x => S t g x * u x) (πN n) :=
    hsg.integrable_mul hu
  have hj : Integrable (fun x => g x * u x) (πN n) :=
    hg.integrable_mul hu
  have heq : scalar S g u t - pairing g u =
      inner ℝ (hd.toLp (S t g - g)) (hu.toLp u) := by
    unfold scalar pairing
    rw [← integral_sub hi hj, slope_inner_eq hd hu]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, sub_mul]
  have hcs : ‖inner ℝ (hd.toLp (S t g - g)) (hu.toLp u)‖ ≤
      ‖hd.toLp (S t g - g)‖ * ‖hu.toLp u‖ := by
    apply norm_inner_le_norm
  rw [heq]
  simpa only [Real.norm_eq_abs, Lp.norm_toLp, tnorm] using hcs

end FormSlope

end Landau
