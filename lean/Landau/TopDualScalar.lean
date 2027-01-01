-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem top_dual_sum_sq {r t b d B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hr : r^2 ≤ B*b) (ht : t^2 ≤ C*d) :
    (r+t)^2 ≤ (B+C)*(b+d) := by
  have hsq : (2*r*t)^2 ≤ (B*d+C*b)^2 := by
    calc
      (2*r*t)^2 = 4 * (r^2 * t^2) := by ring
      _ ≤ 4 * ((B*b) * (C*d)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hr ht (sq_nonneg t) (mul_nonneg hB hb)) (by norm_num)
      _ ≤ (B*d+C*b)^2 := by
        nlinarith only [sq_nonneg (B*d-C*b)]
  have hcross : 2*r*t ≤ B*d+C*b := by
    have hnon : 0 ≤ B*d+C*b :=
      add_nonneg (mul_nonneg hB hd) (mul_nonneg hC hb)
    by_contra! hlt
    have hdiff : 0 < 2*r*t - (B*d+C*b) := sub_pos.mpr hlt
    have hsum : 0 < 2*r*t + (B*d+C*b) :=
      add_pos_of_pos_of_nonneg (lt_of_le_of_lt hnon hlt) hnon
    nlinarith only [hsq, mul_pos hdiff hsum]
  nlinarith only [hr, ht, hcross]

private theorem top_dual_energy {m u p r t a b d E : ℝ}
    (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 < 1-u)
    (hp : p^2 ≤ 3*m*(1-u)*a)
    (hrt : (r+t)^2 ≤ 3*m*u*(b+d))
    (hE : 3*u*a + 3*(1-u)*(b+d) ≤ E) :
    (u*p-(1-u)*(r+t))^2 ≤ 2*m*u*(1-u)*E := by
  calc
    (u*p-(1-u)*(r+t))^2
        ≤ 2*(u*p)^2 + 2*((1-u)*(r+t))^2 := by
          nlinarith only [sq_nonneg (u*p+(1-u)*(r+t))]
    _ = 2*u^2*p^2 + 2*(1-u)^2*(r+t)^2 := by ring
    _ ≤ 2*u^2*(3*m*(1-u)*a) + 2*(1-u)^2*(3*m*u*(b+d)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left hrt (by positivity))
    _ = 2*m*u*(1-u)*(3*u*a + 3*(1-u)*(b+d)) := by ring
    _ ≤ 2*m*u*(1-u)*E :=
      mul_le_mul_of_nonneg_left hE (by positivity)

private theorem top_dual_rescale {m u q x E : ℝ}
    (hm : 0 < m) (hv : (9:ℝ)/10 ≤ 1-u)
    (hq : 0 ≤ q) (hqu : q*u ≤ 1) (hE : 0 ≤ E)
    (hx : x^2 ≤ 2*m*u*(1-u)*E) :
    (-q/(2*(1-u)) * (2*x))^2 ≤ 20/9 * m * q * E := by
  have hvpos : 0 < 1-u := by linarith only [hv]
  have hk : 2*(q*u) ≤ 20/9*(1-u) := by
    linarith only [hv, hqu]
  rw [div_mul_eq_mul_div, div_pow, div_le_iff₀ (by positivity)]
  calc
    (-q * (2*x))^2 = 4*q^2*x^2 := by ring
    _ ≤ 4*q^2*(2*m*u*(1-u)*E) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 2*(q*u)*(4*m*q*E*(1-u)) := by ring
    _ ≤ 20/9*(1-u)*(4*m*q*E*(1-u)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = 20/9 * m * q * E * (2*(1-u))^2 := by ring

theorem top_dual_scalar {m ε u c p r t a b d B C E : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hu : u ∈ Icc (0:ℝ) (1/10)) (hc : c ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hbc : B + C = 3*m*u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp : p^2 ≤ 3*m*(1-u)*a) (hr : r^2 ≤ B*b) (ht : t^2 ≤ C*d)
    (hE : 3*u*a + 3*(1-u)*(b+d) ≤ E) :
    (-(c/(u+ε))/(2*(1-u)) * (2*(u*p-(1-u)*(r+t))))^2 ≤
      20/9 * m * (c/(u+ε)) * E := by
  have hu0 : 0 ≤ u := hu.1
  have hc0 : 0 ≤ c := hc.1
  have hv : (9:ℝ)/10 ≤ 1-u := by linarith only [hu.2]
  have hvpos : 0 < 1-u := by linarith only [hv]
  have hden : 0 < u+ε := add_pos_of_nonneg_of_pos hu0 he
  have hrt : (r+t)^2 ≤ 3*m*u*(b+d) := by
    rw [← hbc]
    exact top_dual_sum_sq hB hC hb hd hr ht
  have hx : (u*p-(1-u)*(r+t))^2 ≤ 2*m*u*(1-u)*E :=
    top_dual_energy hm hu0 hvpos hp hrt hE
  have hE0 : 0 ≤ E := by
    apply le_trans _ hE
    positivity
  have hq : 0 ≤ c/(u+ε) := div_nonneg hc0 hden.le
  have hqu : c/(u+ε)*u ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    calc
      c*u ≤ 1*u := mul_le_mul_of_nonneg_right hc.2 hu0
      _ ≤ 1*(u+ε) := by linarith only [he]
  exact top_dual_rescale hm hv hq hqu hE0 hx

end Landau
