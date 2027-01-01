-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem eta_nonnegative {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eta x := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp [eta]
  · have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hlog
    unfold eta
    linarith

theorem eta_data {n : ℕ} {u : Field n} (hd : Density (πN n) u) (hf : FiniteH (πN n) u) :
    Integrable (fun x => eta (u x)) (πN n) ∧
    (0 : Field n) ≤ᵐ[πN n] (fun x => eta (u x)) ∧
    (∫ x, eta (u x) ∂πN n) = H (πN n) u := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hu := density_integrable hd
  unfold FiniteH at hf
  have hsub : Integrable (fun x => u x * log (u x) - u x) (πN n) :=
    hf.sub hu
  have hone : Integrable (fun _ : Gas n => (1 : ℝ)) (πN n) :=
    integrable_const _
  refine ⟨hsub.add hone, ?_, ?_⟩
  · filter_upwards [hd.nonneg] with x hx
    exact eta_nonnegative hx
  · unfold eta H
    rw [integral_add hsub hone, integral_sub hf hu, hd.mass]
    simp [integral_const]

theorem dual_drift {n : ℕ} {b c : ℝ} {u g v : Field n}
    (hu : MemLp u 2 (πN n)) (hp : (0 : Field n) ≤ᵐ[πN n] u)
    (hg : MemLp g 2 (πN n)) (hv : MemLp v 2 (πN n))
    (bound : ∀ᵐ x ∂πN n, g x ≤ b - c * v x) :
    pairing u g ≤ b * (∫ x, u x ∂πN n) - c * pairing u v := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hiu : Integrable u (πN n) := hu.integrable (by norm_num)
  have hug : Integrable (fun x => u x * g x) (πN n) :=
    hu.integrable_mul hg
  have huv : Integrable (fun x => u x * v x) (πN n) :=
    hu.integrable_mul hv
  have hbu : Integrable (fun x => b * u x) (πN n) :=
    hiu.const_mul b
  have hcuv : Integrable (fun x => c * (u x * v x)) (πN n) :=
    huv.const_mul c
  unfold pairing
  calc
    (∫ x, u x * g x ∂πN n) ≤
        ∫ x, b * u x - c * (u x * v x) ∂πN n := by
      apply integral_mono_ae hug (hbu.sub hcuv)
      filter_upwards [hp, bound] with x hx hbound
      change 0 ≤ u x at hx
      calc
        u x * g x ≤ u x * (b - c * v x) :=
          mul_le_mul_of_nonneg_left hbound hx
        _ = b * u x - c * (u x * v x) := by ring
    _ = b * (∫ x, u x ∂πN n) - c * (∫ x, u x * v x ∂πN n) := by
      rw [integral_sub hbu hcuv, integral_const_mul, integral_const_mul]

end Landau
