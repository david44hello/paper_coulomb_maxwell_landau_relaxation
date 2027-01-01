-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.NLNormalize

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

private lemma projected_affine_integral (v : V) (t : ℝ) (ht : 0 < t)
    (g : V → ℝ) :
    (∫ x : V, g (v + t • x)) = (t ^ 3)⁻¹ * (∫ x : V, g x) := by
  let w : V → ℝ := fun y => g (v + y)
  have hw : (∫ y : V, w y) = ∫ y : V, g y := by
    unfold w
    rw [integral_add_left_eq_self]
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V, finrank_euclideanSpace]
  change (∫ x : V, w (t • x)) = _
  rw [Measure.integral_comp_smul, hw]
  simp [hdim, abs_inv, abs_pow, abs_of_pos ht, smul_eq_mul]

theorem projected_affine (v : V) (T : ℝ) (hT : 6 ≤ 21*T)
    (f : V → ℝ) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f volume) :
    Integrable (fun x : V => f (v + √T • x)) volume ∧
    (∫ x : V, f (v + √T • x)) ≤ 8 * (∫ x : V, f x) := by
  have hT0 : 0 < T := by linarith
  have ht : 0 < √T := by positivity
  have hmass : 0 ≤ ∫ x : V, f x := integral_nonneg hp
  constructor
  · have hm : Integrable maxwellian volume := by
      by_contra hn
      have he := maxwell_mass
      rw [integral_undef hn] at he
      exact zero_ne_one he
    let g : V → ℝ := fun y => f y + maxwellian y
    have hg : 0 < ∫ y : V, g y := by
      unfold g
      rw [integral_add hi hm, maxwell_mass]
      linarith
    have hgi : Integrable (fun x : V => g (v + √T • x)) volume := by
      by_contra hn
      have hpos : 0 < ∫ x : V, g (v + √T • x) := by
        rw [projected_affine_integral v (√T) ht g]
        exact mul_pos (by positivity) hg
      rw [integral_undef hn] at hpos
      exact (lt_irrefl 0) hpos
    have hmeas : Measurable (fun x : V => v + √T • x) := by
      fun_prop
    refine hgi.mono' (hf.comp hmeas).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖f (v + √T • x)‖ ≤ f (v + √T • x) + maxwellian (v + √T • x)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    apply le_add_of_nonneg_right
    unfold maxwellian
    positivity
  · have hhalf : (1 / 2 : ℝ) ≤ √T := by
      nlinarith [Real.sq_sqrt hT0.le]
    have hcube : (1 / 2 : ℝ) ^ 3 ≤ (√T) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hhalf 3
    have hfactor : ((√T) ^ 3)⁻¹ ≤ 8 := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith
    rw [projected_affine_integral v (√T) ht f]
    exact mul_le_mul_of_nonneg_right hfactor hmass

end Peel

end Landau
