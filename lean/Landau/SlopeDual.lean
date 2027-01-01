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

private lemma dual_pair_comm (a b : Field n) :
    pairing a b = pairing b a := by
  unfold pairing
  apply integral_congr_ae
  exact Eventually.of_forall fun x => mul_comm (a x) (b x)

private lemma dual_pair_self (hu : MemLp u 2 (πN n)) :
    pairing u u = tnorm u ^ 2 := by
  calc
    pairing u u = inner ℝ (hu.toLp u) (hu.toLp u) := by
      rw [L2.inner_def]
      unfold pairing
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, pow_two]
    _ = ‖hu.toLp u‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = tnorm u ^ 2 := by
      rw [Lp.norm_toLp, tnorm]

theorem dual_step (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hg : MemLp g 2 (πN n)) (ht : 0 < t) (ε : ℝ)
    (h : ∀ u, MemLp u 2 (πN n) →
      |(scalar S f u t - scalar S f u 0)/t - pairing g u| ≤ ε * tnorm u)
    (he : 0 < ε) : tnorm (stepError S f g t) ≤ ε := by
  have hSf : MemLp (S t f) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) t ht.le f hf).1
  let v := stepError S f g t
  have hv : MemLp v 2 (πN n) := by
    exact ((hSf.sub hf).const_smul t⁻¹).sub hg
  have hpair : pairing (S t f) v =
      pairing f v + t * (pairing g v + pairing v v) := by
    rw [dual_pair_comm (S t f) v, dual_pair_comm f v, dual_pair_comm g v]
    exact pairing_error hs ht hv hf hg
  have hid : (scalar S f v t - scalar S f v 0) / t - pairing g v =
      pairing v v := by
    unfold scalar
    rw [hs.start f, hpair]
    apply sub_eq_iff_eq_add.mpr
    apply (div_eq_iff ht.ne').mpr
    ring
  have hbound := h v hv
  rw [hid, dual_pair_self hv, abs_of_nonneg (sq_nonneg _), pow_two] at hbound
  change tnorm v ≤ ε
  have hv0 : 0 ≤ tnorm v := ENNReal.toReal_nonneg
  rcases hv0.eq_or_lt with hz | hp
  · exact hz.symm.le.trans he.le
  · exact le_of_mul_le_mul_right hbound hp

end FormSlope

end Landau
