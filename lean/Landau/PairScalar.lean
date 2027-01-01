-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pair_log_lower {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ log x := by
  let f : ℝ → ℝ := fun y => log y - 2 * (y - 1) / (y + 1)
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f ((y - 1)^2 / (y * (y + 1)^2)) y := by
    have hp : 0 < y + 1 := by positivity
    have hi : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
    have hn : HasDerivAt (fun z : ℝ => 2 * (z - 1)) (2 * 1) y :=
      (hi.sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have hq : HasDerivAt (fun z : ℝ => z + 1) 1 y :=
      hi.add_const (1 : ℝ)
    have he : (y - 1)^2 / (y * (y + 1)^2) =
        y⁻¹ - (2 * 1 * (y + 1) - 2 * (y - 1) * 1) / (y + 1)^2 := by
      field_simp
      <;> ring
    rw [he]
    exact (Real.hasDerivAt_log hy.ne').sub (hn.div hq hp.ne')
  have hpos {y : ℝ} (hy : y ∈ Ici (1 : ℝ)) : 0 < y :=
    lt_of_lt_of_le zero_lt_one (mem_Ici.mp hy)
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro y hy
      exact (hd y (hpos hy)).continuousAt.continuousWithinAt
    · intro y hy
      exact (hd y (hpos (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 < y := hpos (interior_subset hy)
      rw [(hd y hy').deriv]
      positivity
  have hl : f 1 ≤ f x :=
    hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have hf : f 1 = 0 := by simp [f]
  rw [hf] at hl
  exact sub_nonneg.mp hl

private lemma pair_log_ordered {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hvu : v ≤ u) :
    4 * ((u - v) * (u - v)) ≤
      (u^2 - v^2) * (log (u^2) - log (v^2)) := by
  have hx : 1 ≤ u / v := by
    apply (le_div_iff₀ hv).mpr
    simpa only [one_mul] using hvu
  have hl := pair_log_lower hx
  rw [Real.log_div hu.ne' hv.ne'] at hl
  have hd : 0 < u / v + 1 := by positivity
  have hs := (div_le_iff₀ hd).mp hl
  have h : 2 * (u - v) ≤ (log u - log v) * (u + v) := by
    calc
      2 * (u - v) = 2 * (u / v - 1) * v := by
        rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hv.ne', one_mul]
      _ ≤ (log u - log v) * (u / v + 1) * v :=
        mul_le_mul_of_nonneg_right hs hv.le
      _ = (log u - log v) * (u + v) := by
        rw [mul_assoc, add_mul, div_mul_cancel₀ _ hv.ne', one_mul]
  have hn : 0 ≤ 2 * (u - v) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hvu)
  calc
    4 * ((u - v) * (u - v)) = (2 * (u - v)) * (2 * (u - v)) := by
      ring
    _ ≤ (2 * (u - v)) * ((log u - log v) * (u + v)) :=
      mul_le_mul_of_nonneg_left h hn
    _ = (u^2 - v^2) * (log (u^2) - log (v^2)) := by
      rw [sq u, sq v, Real.log_mul hu.ne' hu.ne', Real.log_mul hv.ne' hv.ne']
      ring

theorem sqrt_log_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * ((√a - √b)*(√a - √b)) ≤ (a-b)*(log a-log b) := by
  have hu : 0 < √a := Real.sqrt_pos.2 ha
  have hv : 0 < √b := Real.sqrt_pos.2 hb
  rcases le_total (√b) (√a) with h | h
  · simpa only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] using
      pair_log_ordered hu hv h
  · have hp := pair_log_ordered hv hu h
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at hp
    calc
      4 * ((√a - √b)*(√a - √b)) =
          4 * ((√b - √a)*(√b - √a)) := by ring
      _ ≤ (b-a)*(log b-log a) := hp
      _ = (a-b)*(log a-log b) := by ring

end Landau
