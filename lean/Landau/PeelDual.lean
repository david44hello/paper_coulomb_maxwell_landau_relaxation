-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRawNorm
public import Landau.PeelZero
public import Landau.MarkLin

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

theorem raw_dual (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 ≤ u x)
    {s : Field n} {M : ℝ} (hb : Boxed s M) (hB : 0 ≤ B)
    (he : (∫ y, exp (s y) ∂πN n) ≤ B) :
    (∫ y, u y ^ 2 * s y ∂πN n) ≤ rawH (squareData u) + B * (∫ y, u y ^ 2 ∂πN n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let m : ℝ := ∫ y, u y ^ 2 ∂πN n
  have hm : 0 ≤ m := integral_nonneg (fun y => sq_nonneg (u y))
  rcases lt_or_eq_of_le hm with hpos | hzero
  · let w : Field n := fun y => (√m)⁻¹ * u y
    have hnorm : Density (πN n) (squareData w) ∧
        FiniteH (πN n) (squareData w) ∧
        rawH (squareData u) = m * H (πN n) (squareData w) :=
      (raw_normalized u hu hp (m := m) rfl hpos).2.2
    obtain ⟨hd, hh, hH⟩ := hnorm
    have hi : Integrable (fun y => squareData w y * s y) (πN n) := by
      refine ((density_integrable hd).mul_const M).mono'
        (hd.meas.mul hb.meas).aestronglyMeasurable ?_
      filter_upwards [hd.nonneg] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy (hb.bound y).1)]
      exact mul_le_mul_of_nonneg_left (hb.bound y).2 hy
    have hbox : Boxed (fun y => exp (s y)) (exp M) := by
      refine ⟨Real.continuous_exp.measurable.comp hb.meas, ?_⟩
      intro y
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (hb.bound y).2⟩
    have ht := mark_nonnegative_test (s := s) hd hh hi hbox.integrable he
    have hw (y : Gas n) : m * squareData w y = u y ^ 2 := by
      change m * ((√m)⁻¹ * u y) ^ 2 = u y ^ 2
      rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le, ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]
    calc
      (∫ y, u y ^ 2 * s y ∂πN n) =
          m * (∫ y, squareData w y * s y ∂πN n) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with y
            rw [← mul_assoc, hw y]
      _ ≤ m * (H (πN n) (squareData w) + B) :=
        mul_le_mul_of_nonneg_left ht hpos.le
      _ = rawH (squareData u) + B * m := by
        rw [hH, mul_add, mul_comm m B]
  · have hz : (∫ y, u y ^ 2 ∂πN n) = 0 := hzero.symm
    have hc : Continuous (fun y => u y ^ 2) := by
      have hsq : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
      exact hsq.comp hu.continuous
    have hi : Integrable (fun y => u y ^ 2) (πN n) :=
      memLp_one_iff_integrable.mp (shell_bounded hc 1)
    have hn : 0 ≤ᵐ[πN n] (fun y => u y ^ 2) :=
      Eventually.of_forall (fun y => sq_nonneg (u y))
    have hae : (fun y => u y ^ 2) =ᵐ[πN n] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
    have hmul : (∫ y, u y ^ 2 * s y ∂πN n) = 0 := by
      calc
        _ = ∫ _y : Gas n, (0 : ℝ) ∂πN n := by
          apply integral_congr_ae
          filter_upwards [hae] with y hy
          change u y ^ 2 = 0 at hy
          rw [hy, zero_mul]
        _ = 0 := by simp
    simp only [hmul, rawH_zero hu.continuous hz, hz, mul_zero, add_zero, le_refl]

end Peel

end Landau
