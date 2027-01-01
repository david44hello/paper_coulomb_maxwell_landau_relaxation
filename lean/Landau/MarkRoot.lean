-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth
public import Landau.RootGrad

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma mark_root_deriv_bound (t : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => √((s ^ 2 + ε) / c)) d t ∧
      d ^ 2 ≤ c⁻¹ := by
  have hp : 0 < (t ^ 2 + ε) / c := div_pos (by positivity) hc
  have hq : HasDerivAt (fun s : ℝ => (s ^ 2 + ε) / c) (2 * t / c) t := by
    simpa using (((hasDerivAt_id' t).pow 2).add_const ε).div_const c
  refine ⟨(2 * t / c) / (2 * √((t ^ 2 + ε) / c)), hq.sqrt hp.ne', ?_⟩
  rw [div_pow, mul_pow (2 : ℝ) (√((t ^ 2 + ε) / c)), Real.sq_sqrt hp.le]
  apply (div_le_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ) ^ 2) hp)).2
  calc
    (2 * t / c) ^ 2 = c⁻¹ * (2 ^ 2 * (t ^ 2 / c)) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ c⁻¹ * (2 ^ 2 * ((t ^ 2 + ε) / c)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) hc.le)
          (sq_nonneg _))
        (inv_nonneg.mpr hc.le)

private lemma mark_grad_comp_scalar {n : ℕ} {f : Field n} {g : ℝ → ℝ}
    {x : Gas n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g d (f x)) (i : Idx n) :
    grad (g ∘ f) x i = d • grad f x i := by
  have hcomp := hg.hasFDerivAt.comp x hf.hasFDerivAt
  ext k
  let v : Gas n := Pi.single i (EuclideanSpace.single k 1)
  change fderiv ℝ (g ∘ f) x v = d * fderiv ℝ f x v
  rw [hcomp.fderiv]
  exact mul_comm (fderiv ℝ f x v) d

private lemma mark_cross_smul_right (v w : V) (a : ℝ) :
    cross v (a • w) = a • cross v w := by
  change WithLp.toLp 2 (v.ofLp ⨯₃ (a • w.ofLp)) =
    WithLp.toLp 2 (a • (v.ofLp ⨯₃ w.ofLp))
  rw [map_smul]

private lemma mark_rotation_comp_scalar {n : ℕ} {f : Field n} {g : ℝ → ℝ}
    {x : Gas n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g d (f x)) (i j : Idx n) :
    rotation (g ∘ f) i j x = d • rotation f i j x := by
  unfold rotation
  rw [mark_grad_comp_scalar hf hg i, mark_grad_comp_scalar hf hg j,
    ← smul_sub, mark_cross_smul_right]

private lemma mark_regularCost_le {n : ℕ} {γ ε : ℝ} {G g : Flux n} {a : ℝ}
    (ha : 0 ≤ a)
    (hbound : ∀ (i j : Idx n) (x : Gas n),
      ‖G i j x‖ ^ 2 ≤ a * ‖g i j x‖ ^ 2) :
    regularCost γ ε G ≤ ENNReal.ofReal a * regularCost γ ε g := by
  unfold regularCost
  rw [mul_left_comm (ENNReal.ofReal a)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h := ENNReal.ofReal_le_ofReal (hbound i j x)
  rw [ENNReal.ofReal_mul ha] at h
  rw [mul_left_comm (ENNReal.ofReal a)]
  exact mul_le_mul_of_nonneg_left h zero_le

theorem mark_root_cost {n : ℕ} (γ : ℝ) {f : Field n} (hf : ContDiff ℝ ∞ f)
    {ε : ℝ} (he : 0 < ε) (hc : 0 < normalizer f ε) :
    regularCost γ 1 (rotation (fun x => √(regularDensity f ε x))) ≤
      ENNReal.ofReal ((normalizer f ε)⁻¹) * regularCost γ 1 (rotation f) := by
  apply mark_regularCost_le (inv_nonneg.mpr hc.le)
  intro i j x
  obtain ⟨d, hd, hd2⟩ := mark_root_deriv_bound (f x) he hc
  have hrot := mark_rotation_comp_scalar (hf.differentiable (by simp) x) hd i j
  change rotation (fun y => √(regularDensity f ε y)) i j x =
    d • rotation f i j x at hrot
  rw [hrot, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)

end Landau
