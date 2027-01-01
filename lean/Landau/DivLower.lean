-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem hardy_div_scalar {m u l r t ε c d b : ℝ}
    (hm : 5 ≤ m) (hu : u ∈ Icc (0:ℝ) (1/10)) (hl : l = 3*(1-u))
    (hr : r ∈ Icc (0:ℝ) (3*u)) (ht : t ∈ Icc (0:ℝ) (3*u))
    (he : 0 < ε) (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : -12*b ≤ d) :
    m/2 * (c/(u+ε)) - 24*b ≤
      (3*(m-1) - ((m-1) + (l+r)/(l-r) + (l+t)/(l-t))/(1-u) +
       2*u/(1-u) - 2*u/(u+ε)) * (c/(u+ε)) + 2*d*(u/(u+ε)) := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1/10 := hu.2
  have h1 : 0 < 1-u := by linarith
  have hue : 0 < u+ε := add_pos_of_nonneg_of_pos hu0 he
  have hratio : ∀ x : ℝ, x ≤ 3*u → (l+x)/(l-x) ≤ 5/4 := by
    intro x hx
    have hpos : 0 < l-x := by linarith
    apply (div_le_iff₀ hpos).2
    linarith
  have hratio_r := hratio r hr.2
  have hratio_t := hratio t ht.2
  have hM : 0 ≤ ((m-1) + 5/2) * (10/9) := by
    linarith
  have hdiv :
      ((m-1) + (l+r)/(l-r) + (l+t)/(l-t))/(1-u) ≤
        ((m-1) + 5/2) * (10/9) := by
    apply (div_le_iff₀ h1).2
    calc
      _ ≤ (m-1) + 5/2 := by
        linarith only [hratio_r, hratio_t]
      _ = ((m-1) + 5/2) * (10/9) * (9/10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hu1]) hM
  have hfrac : u/(u+ε) ≤ 1 := by
    apply (div_le_iff₀ hue).2
    linarith
  have hfrac2 : 2*u/(u+ε) ≤ 2 := by
    apply (div_le_iff₀ hue).2
    linarith
  have hnonneg : 0 ≤ 2*u/(1-u) := by
    exact div_nonneg (mul_nonneg (by norm_num) hu0) h1.le
  have hcoef :
      m/2 ≤ 3*(m-1) - ((m-1) + (l+r)/(l-r) + (l+t)/(l-t))/(1-u) +
        2*u/(1-u) - 2*u/(u+ε) := by
    linarith only [hm, hdiv, hnonneg, hfrac2]
  have hlast : -(24*b) ≤ 2*d*(u/(u+ε)) := by
    have hp := mul_le_mul_of_nonneg_right hd (div_nonneg hu0 hue.le)
    have hq := mul_le_mul_of_nonneg_left hfrac hb
    linarith only [hp, hq]
  rw [sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef (div_nonneg hc hue.le)) hlast

end Landau
