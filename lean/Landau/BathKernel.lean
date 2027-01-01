-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathBasic
public import Landau.BathPairIntegral
public import Landau.BathOuterWeight
public import Landau.BathScore
public import Landau.NLExample

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem kernel_meas (γ R : ℝ) :
    Measurable (fun z : V × V => kernel γ R z.1 z.2) := by
  unfold kernel gas maxwellian weight
  fun_prop

theorem kernel_bound {C : ℝ} (hc : 0 < C) (hr : 2 ≤ R)
    (hinner : ∀ w : V, Integrable (fun v => gas R v * ‖v-w‖^(γ+2)) volume ∧
      (∫ v, gas R v * ‖v-w‖^(γ+2)) ≤ R^(γ+2) * (C+2*‖w‖^2)) :
    (∫⁻ z : V × V, ENNReal.ofReal (kernel γ R z.1 z.2) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (R^(γ+2) * ∫ w : V, gas (1/2) w * (C+2*‖w‖^2) * ‖w‖^2) := by
  have hR : 0 < R := by linarith
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hcold := gas_positive hhalf
  have hn (v w : V) : 0 ≤ kernel γ R v w := by
    unfold kernel weight
    have := hcold w
    have := gas_positive hR v
    positivity
  obtain ⟨_,_,h4⟩ := fourth_scaling
  obtain ⟨hi,hpos⟩ := weighted_outer (gas_data hhalf).2.2.2.2.1 (h4 _ hhalf).1 hc
  have he (w v : V) : kernel γ R v w =
      gas R v * ‖v-w‖^(γ+2) * (gas (1/2) w * ‖w‖^2) := by
    unfold kernel weight
    ring
  rw [← integral_const_mul]
  apply pair_integral (kernel_meas γ R) hn _ (hi.const_mul (R^(γ+2)))
    (fun w => mul_nonneg (Real.rpow_nonneg hR.le _) (hpos w))
  · intro w
    simp_rw [he w, integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hinner w).2
      (mul_nonneg (hcold w).le (sq_nonneg _))).trans_eq ?_
    ring
  · intro w
    simp_rw [he w]
    exact (hinner w).1.mul_const _

theorem weak_sample (hr : 2 ≤ R) : WeakRoot (sample R) (slope R) := by
  obtain ⟨hc,_,_,hp,_⟩ := sample_bounds hr
  have he : (fun x => WithLp.toLp 2 fun j : Fin 3 =>
      fderiv ℝ (fun v => √(sample R v)) x (EuclideanSpace.single j 1)) = slope R := by
    funext x
    ext j
    exact sample_gradient hr x (hp x) j
  rw [← he]
  exact root_when_smooth hc hp

end Bath

end Landau
