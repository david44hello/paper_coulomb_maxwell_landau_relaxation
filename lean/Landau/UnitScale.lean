-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.UnitSphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace UnitSphere

private theorem continuous_ambient_grad {f : Field 5} (hf : ContDiff ℝ ∞ f) :
    Continuous (grad f) := by
  let L : (Gas 5 →L[ℝ] ℝ) →ₗ[ℝ] Gas 5 :=
    { toFun := fun A i => WithLp.toLp 2 fun k =>
        A (Pi.single i (EuclideanSpace.single k 1))
      map_add' := by
        intro A B
        rfl
      map_smul' := by
        intro c A
        rfl }
  exact L.continuous_of_finiteDimensional.comp
    (hf.continuous_fderiv (by simp))

private theorem continuous_projected_energy {f : Field 5} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => energy (projected x (grad f x))) := by
  have hg : Continuous (grad f) := continuous_ambient_grad hf
  have hcoord (i : Idx 5) : Continuous (fun x => grad f x i) :=
    (continuous_apply i).comp hg
  have hsum : Continuous (fun x => ∑ j, grad f x j) := by
    fun_prop
  have hinner : Continuous (fun x : Gas 5 => ∑ r, inner ℝ (x r) (grad f x r)) := by
    fun_prop
  have hp (i : Idx 5) : Continuous (fun x => projected x (grad f x) i) := by
    unfold projected center
    fun_prop
  unfold energy
  fun_prop

private theorem energy_sqrt_scale (v : Gas 5) :
    energy (√(21:ℝ) • v) = 21 * energy v := by
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21), Finset.mul_sum]

theorem project_cost {g : Field 5}
    (h : ∀ x : Gas 5, projected ((√(21:ℝ))⁻¹ • x)
      (grad (lift g) ((√(21:ℝ))⁻¹ • x)) = √(21:ℝ) • sphereGrad g x)
    (hg : ContDiff ℝ ∞ (lift g)) :
    cost (lift g) = ENNReal.ofReal 21 * round g := by
  have hm : Measurable (fun x =>
      ENNReal.ofReal (energy (projected x (grad (lift g) x)))) :=
    (continuous_projected_energy hg).measurable.ennreal_ofReal
  have hs : Measurable (fun x : Gas 5 => (√(21:ℝ))⁻¹ • x) := by
    fun_prop
  unfold cost prob round
  rw [lintegral_map hm hs]
  calc
    _ = ∫⁻ x, ENNReal.ofReal 21 *
        ENNReal.ofReal (energy (sphereGrad g x)) ∂πN 5 := by
      apply lintegral_congr_ae
      filter_upwards with x
      rw [h x, energy_sqrt_scale,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 21)]
    _ = _ := by
      apply lintegral_const_mul'
      exact ENNReal.ofReal_ne_top

end UnitSphere

end Landau
