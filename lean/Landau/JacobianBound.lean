-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem log_jacobian_estimate {C n m E T logg : ℝ}
    (hc : 0 ≤ C) (hn : 12 ≤ n) (hm : 0 ≤ m) (hm' : 11 ≤ n-m)
    (he : 48*m ≤ E) (ht : 1/4 ≤ T) (hd : 1-T ≤ E/(2*n))
    (hg : -logg ≤ C*m + (3*(n-m)-5)/2*log (1/T)) :
    -logg ≤ (C+3)*E := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < T := by linarith
  have he0 : 0 ≤ E := by linarith
  have hlog : log (1/T) ≤ 2*E/n := by
    calc
      log (1/T) ≤ 1/T - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      _ = (1-T)/T := by rw [sub_div, div_self ht0.ne']
      _ ≤ 2*E/n := by
        apply (div_le_iff₀ ht0).2
        calc
          1-T ≤ E/(2*n) := hd
          _ = 2*E/n * (1/4) := by field_simp <;> ring
          _ ≤ 2*E/n * T :=
            mul_le_mul_of_nonneg_left ht (by positivity)
  calc
    -logg ≤ C*m + (3*(n-m)-5)/2*log (1/T) := hg
    _ ≤ C*E + (3*(n-m)-5)/2*(2*E/n) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hc)
        (mul_le_mul_of_nonneg_left hlog (by linarith))
    _ ≤ C*E + (3*n)/2*(2*E/n) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = (C+3)*E := by field_simp <;> ring

theorem coin_cost {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    -(p*log p) - (1-p)*log (1-p) ≤ log 2 := by
  have htwo : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hp with h0 | h0
  · subst p
    simpa using htwo
  rcases eq_or_lt_of_le hp' with h1 | h1
  · subst p
    simpa using htwo
  have aux (x : ℝ) (hx : 0 < x) :
      -(x*log x) ≤ 1/2 - x + x*log 2 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (1/2)/x by positivity)
    have h' := mul_le_mul_of_nonneg_right h hx.le
    rw [sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h'
    rw [Real.log_div (by norm_num) hx.ne',
      Real.log_div (by norm_num) (by norm_num), Real.log_one] at h'
    linarith
  linarith [aux p h0, aux (1-p) (sub_pos.mpr h1)]

end Landau
