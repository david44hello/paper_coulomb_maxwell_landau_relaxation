-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem entropy_small_u {a J u h : ℝ} (ha : 0 < a) (hj : 0 ≤ J)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hh : h ≤ 2*a*log (1+J/a)+5*a) :
    h ≤ 7*a/u+2*u*J := by
  have hp : 0 < 1 + J / a := by positivity
  have hm := Real.log_le_sub_one_of_pos (mul_pos hu hp)
  rw [Real.log_mul hu.ne' hp.ne'] at hm
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hi
  have hl : log (1 + J / a) ≤ u⁻¹ + u * (J / a) := by
    nlinarith only [hm, hi, hu1]
  have hau : a ≤ a * u⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hu]
    exact mul_le_of_le_one_right ha.le hu1
  have hl' := mul_le_mul_of_nonneg_left hl ha.le
  have he : a * (u * (J / a)) = u * J := by
    field_simp
  rw [mul_add, he] at hl'
  rw [div_eq_mul_inv]
  nlinarith only [hh, hl', hau]

theorem conditional_distance {q a s : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (ha2 : a ≤ 2)
    (hs : (√q-1)^2 + √q*a ≤ s) :
    q*a ≤ 8*s := by
  have hr := Real.sqrt_nonneg q
  have hra := mul_nonneg hr ha
  have he : q * a = (√q)^2 * a := by
    rw [Real.sq_sqrt hq]
  rw [he]
  rcases le_total (√q) 2 with h | h
  · have hb := mul_nonneg (sub_nonneg.mpr h) hra
    nlinarith only [hs, hb, hra, sq_nonneg (√q - 1)]
  · have hb := mul_le_mul_of_nonneg_left ha2 (sq_nonneg (√q))
    have hc := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 3 * √q - 2 by linarith)
    nlinarith only [hs, hb, hc, hra]

private lemma log_upper_aux {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ y * y - 1 - 2 * (y * log y) := by
  let f : ℝ → ℝ := fun t => t * t - 1 - 2 * (t * log t)
  have hd (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
      HasDerivAt f (2 * (t - 1 - log t)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    have hi : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id t
    have hder := ((hi.mul hi).sub_const (1 : ℝ)).sub
      ((hi.mul (Real.hasDerivAt_log ht0)).const_mul (2 : ℝ))
    convert hder using 1 <;> simp [f, one_div, ht0, mul_inv_cancel₀ ht0] <;> ring
  have hm : MonotoneOn f (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : t ∈ Ici (1 : ℝ) := interior_subset ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      rw [(hd t ht1).deriv]
      exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht0))
  have h := hm (show (1 : ℝ) ∈ Ici (1 : ℝ) from le_rfl)
    (show y ∈ Ici (1 : ℝ) from hy) hy
  simpa [f] using h

private lemma small_density_eta_sq {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) :
    y^2 * log (y^2) - y^2 + 1 ≤ 3 * (y - 1)^2 := by
  rw [pow_two y, Real.log_mul hy.ne' hy.ne']
  rcases le_total y 1 with h | h
  · have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hy) (sq_nonneg y)
    have hc : 0 ≤ (1 - y)^3 := pow_nonneg (sub_nonneg.mpr h) _
    nlinarith only [hlog, hc]
  · have hlog := mul_nonneg hy.le (log_upper_aux h)
    have hc := mul_nonneg (sq_nonneg (y - 1)) (sub_nonneg.mpr hy2)
    nlinarith only [hlog, hc]

theorem small_density_eta {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    x * log x - x + 1 ≤ 3 * (√x - 1)^2 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num
  · have hy : 0 < √x := Real.sqrt_pos.mpr h
    have hy2 : √x ≤ 2 := by
      nlinarith [Real.sq_sqrt h.le]
    simpa only [Real.sq_sqrt h.le] using small_density_eta_sq hy hy2

end Landau
