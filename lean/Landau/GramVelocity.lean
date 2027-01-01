-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem gv_sum {n : ℕ} (L : List (Row n)) (z : Row n)
    (h : ∀ y ∈ L, inner ℝ y z = 0) :
    (L.map fun a => inner ℝ a z • a).sum = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hb : inner ℝ b z = 0 := h b (by simp)
    have hL : (L.map fun a => inner ℝ a z • a).sum = 0 :=
      ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    rw [hL, hb, zero_smul, add_zero]

private theorem gv_remaining {n : ℕ} (L : List (Row n)) (z : Row n)
    (h0 : ∑ i, z i = 0) (h : ∀ y ∈ L, inner ℝ y z = 0) :
    remaining L z = z := by
  have hc : centerRow z = z := by
    ext i
    simp [centerRow, h0]
  unfold remaining
  rw [hc, gv_sum L z h, sub_zero]

private theorem gv_pos {n : ℕ} (a : Row n) (t : ℝ) :
    (0 : ℝ) < 1 + t ^ 2 * ‖a‖ ^ 2 := by
  positivity

private theorem gv_norm {n : ℕ} {x a : Row n} (h1 : ‖x‖ = 1)
    (hn : inner ℝ a x = 0) (t : ℝ) :
    ‖x + t • a‖ = Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2) := by
  have hi : inner ℝ x (t • a) = 0 := by
    rw [real_inner_smul_right, real_inner_comm, hn, mul_zero]
  have hs : ‖x + t • a‖ ^ 2 = 1 + t ^ 2 * ‖a‖ ^ 2 := by
    have hta : ‖t • a‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hadd := norm_add_sq_real x (t • a)
    rw [hi, h1, hta] at hadd
    linarith
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

private theorem gv_deriv {n : ℕ} (x a : Row n) :
    HasDerivAt (fun t : ℝ =>
      (Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2))⁻¹ • (x + t • a)) a 0 := by
  have hq : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖a‖ ^ 2) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖a‖ ^ 2)).const_add (1 : ℝ)
    exact h.congr_deriv (by simp)
  have hr : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2)) 0 0 := by
    have h := hq.sqrt (gv_pos a 0).ne'
    exact h.congr_deriv (by simp)
  have hi : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2))⁻¹) 0 0 := by
    have h := hr.inv (Real.sqrt_pos.mpr (gv_pos a 0)).ne'
    exact h.congr_deriv (by simp)
  have hl : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    exact h.congr_deriv (one_smul ℝ a)
  have h := hi.smul hl
  exact h.congr_deriv (by simp)

private theorem gv_smooth {n : ℕ} (x a : Row n) :
    ContDiff ℝ 1 (fun t : ℝ =>
      (Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2))⁻¹ • (x + t • a)) := by
  have hq : ContDiff ℝ 1 (fun t : ℝ => 1 + t ^ 2 * ‖a‖ ^ 2) := by fun_prop
  have hr : ContDiff ℝ 1 (fun t : ℝ => Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2)) :=
    hq.sqrt (fun t => (gv_pos a t).ne')
  have hi : ContDiff ℝ 1 (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2))⁻¹) :=
    hr.inv (fun t => (Real.sqrt_pos.mpr (gv_pos a t)).ne')
  have hl : ContDiff ℝ 1 (fun t : ℝ => x + t • a) := by fun_prop
  exact hi.smul hl

theorem direction_velocity {n : ℕ} {L : List (Row n)} {x a : Row n}
    (hx : x ∈ rowSphere L)
    (hc : ∑ i, a i = 0) (hn : inner ℝ a x = 0) (ha : ∀ y ∈ L, inner ℝ a y = 0) :
    let y := fun t : ℝ => direction L (x+t • a)
    y 0 = x ∧ (∀ t, y t ∈ rowSphere L) ∧ HasDerivAt y a 0 ∧
      ContDiff ℝ 1 y := by
  have hx' : ‖x‖ = 1 ∧ (∑ i, x i) = 0 ∧ ∀ y ∈ L, inner ℝ y x = 0 := hx
  obtain ⟨h1, h2, h3⟩ := hx'
  have hsum : ∀ t : ℝ, ∑ i, (x + t • a) i = 0 := by
    intro t
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, hc, mul_zero, add_zero]
  have hinner : ∀ t : ℝ, ∀ y ∈ L, inner ℝ y (x + t • a) = 0 := by
    intro t y hy
    have hya : inner ℝ y a = 0 := by
      rw [real_inner_comm]
      exact ha y hy
    rw [inner_add_right, real_inner_smul_right, h3 y hy, hya, mul_zero, add_zero]
  have hrem : ∀ t : ℝ, remaining L (x + t • a) = x + t • a :=
    fun t => gv_remaining L _ (hsum t) (hinner t)
  have hraw : ∀ t : ℝ, direction L (x + t • a) = ‖x + t • a‖⁻¹ • (x + t • a) := by
    intro t
    unfold direction
    rw [hrem t]
  have hdir : ∀ t : ℝ, direction L (x + t • a) =
      (Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2))⁻¹ • (x + t • a) := by
    intro t
    rw [hraw t, gv_norm h1 hn t]
  have hfun : (fun t : ℝ => direction L (x + t • a)) =
      fun t : ℝ => (Real.sqrt (1 + t ^ 2 * ‖a‖ ^ 2))⁻¹ • (x + t • a) :=
    funext hdir
  have hzero : direction L (x + (0 : ℝ) • a) = x := by
    rw [hdir 0]
    simp
  have hsphere : ∀ t : ℝ, direction L (x + t • a) ∈ rowSphere L := by
    intro t
    have hz : ‖x + t • a‖ ≠ 0 := by
      rw [gv_norm h1 hn t]
      exact (Real.sqrt_pos.mpr (gv_pos a t)).ne'
    rw [hraw t]
    have hm1 : ‖‖x + t • a‖⁻¹ • (x + t • a)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
    have hm2 : ∑ i, (‖x + t • a‖⁻¹ • (x + t • a)) i = 0 := by
      have hs : ∀ (c : ℝ) (z : Row n), ∑ i, z i = 0 → ∑ i, (c • z) i = 0 := by
        intro c z h
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum, h, mul_zero]
      exact hs _ _ (hsum t)
    have hm3 : ∀ y ∈ L, inner ℝ y (‖x + t • a‖⁻¹ • (x + t • a)) = 0 := by
      intro y hy
      rw [real_inner_smul_right, hinner t y hy, mul_zero]
    exact ⟨hm1, hm2, hm3⟩
  have hderiv : HasDerivAt (fun t : ℝ => direction L (x + t • a)) a 0 := by
    rw [hfun]
    exact gv_deriv x a
  have hsmooth : ContDiff ℝ 1 (fun t : ℝ => direction L (x + t • a)) := by
    rw [hfun]
    exact gv_smooth x a
  exact ⟨hzero, hsphere, hderiv, hsmooth⟩

end Landau
