-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_mul_integral {n : ℕ} (c : ℝ) (u : Gas n → ℝ≥0∞) :
    ENNReal.ofReal c * (∫⁻ x, u x ∂πN n) =
      ∫⁻ x, ENNReal.ofReal c * u x ∂πN n := by
  symm
  apply lintegral_const_mul'
  exact ENNReal.ofReal_ne_top

private lemma flux_sum_integral {n : ℕ} (a : Idx n → Gas n → ℝ≥0∞)
    (ha : ∀ i, Measurable (a i)) :
    (∑ i, ∫⁻ x, a i x ∂πN n) =
      ∫⁻ x, ∑ i, a i x ∂πN n := by
  symm
  apply lintegral_finsetSum
  intro i _
  exact ha i

private lemma flux_sum_measurable {n : ℕ} (a : Idx n → Gas n → ℝ≥0∞)
    (ha : ∀ i, Measurable (a i)) (s : Finset (Idx n)) :
    Measurable (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

private lemma flux_cost_integral {n : ℕ} (γ : ℝ) (G : Flux n)
    (hG : ∀ i j, Measurable (G i j)) :
    cost γ G =
      ∫⁻ x : Gas n, ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
        (∑ i, ∑ j, pairWeight γ (x i - x j) *
          ENNReal.ofReal (‖G i j x‖ ^ 2)) ∂πN n := by
  let a : Idx n → Idx n → Gas n → ℝ≥0∞ :=
    fun i j x => pairWeight γ (x i - x j) *
      ENNReal.ofReal (‖G i j x‖ ^ 2)
  have ha (i j : Idx n) : Measurable (a i j) := by
    have hw : Measurable (fun x : Gas n => pairWeight γ (x i - x j)) := by
      unfold pairWeight
      fun_prop
    have hg : Measurable (fun x : Gas n => ENNReal.ofReal (‖G i j x‖ ^ 2)) := by
      have h := hG i j
      fun_prop
    exact hw.mul hg
  have hb (i : Idx n) : Measurable (fun x => ∑ j, a i j x) :=
    flux_sum_measurable (a i) (ha i) Finset.univ
  have hs : (∑ i, ∑ j, ∫⁻ x, a i j x ∂πN n) =
      ∫⁻ x, ∑ i, ∑ j, a i j x ∂πN n := by
    calc
      _ = ∑ i, ∫⁻ x, ∑ j, a i j x ∂πN n := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact flux_sum_integral (a i) (ha i)
      _ = _ := flux_sum_integral (fun i x => ∑ j, a i j x) hb
  exact (congrArg
    (fun r : ℝ≥0∞ => ENNReal.ofReal (2 / (Count n * (Count n - 1))) * r)
    hs).trans
      (flux_mul_integral (2 / (Count n * (Count n - 1)))
        (fun x => ∑ i, ∑ j, a i j x))

private lemma flux_norm_cancel {t : ℝ} (ht : 0 < t) (v : V) :
    ENNReal.ofReal t * ENNReal.ofReal (‖(√t)⁻¹ • v‖ ^ 2) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [← ENNReal.ofReal_mul ht.le, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)), mul_pow, inv_pow,
    Real.sq_sqrt ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private lemma flux_affine_sub {n : ℕ} (z : Parameters) (x : Gas n)
    (i j : Idx n) :
    affineTest z x i - affineTest z x j = √z.2 • (x i - x j) := by
  simp only [affineTest, affine, smul_sub]
  abel

theorem flux_lift {n : ℕ} {γ : ℝ} {f : V → ℝ} {g : V → V}
    {z : Parameters} (hZ : 0 < total n f z)
    (hw : ∀ x : V, pairWeight γ x ≤ 4 * pairWeight γ (√z.2 • x))
    (hb : Measurable (costDensity (n := n) γ f g))
    (hm : ∀ i j, Measurable (transportFlux (n := n) f g i j)) :
    ENNReal.ofReal (total n f z) * cost γ (lifted (n := n) f g z) ≤
      4 * jointD n γ f g z := by
  have ha : Measurable (affineTest (n := n) z) := measurable_affine z
  have hl (i j : Idx n) : Measurable (lifted (n := n) f g z i j) := by
    have ht : Measurable (fun x : Gas n =>
        transportFlux f g i j (affineTest z x)) :=
      (hm i j).comp ha
    unfold lifted
    fun_prop
  have hfour : 4 * jointD n γ f g z =
      ∫⁻ x : Gas n, 4 * costDensity γ f g (affineTest z x) ∂πN n := by
    unfold jointD
    symm
    apply lintegral_const_mul
    exact hb.comp ha
  rw [flux_cost_integral γ _ hl, flux_mul_integral, hfour]
  apply lintegral_mono
  intro x
  dsimp only [costDensity]
  rw [mul_left_comm (ENNReal.ofReal (total n f z)),
    mul_left_comm (4 : ℝ≥0∞)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm (ENNReal.ofReal (total n f z)), lifted,
    flux_norm_cancel hZ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  rw [flux_affine_sub]
  exact hw (x i - x j)

end Landau
