-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RadialDom
public import Landau.FixedPair
public import Landau.L2Pass
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma gp_rpow_le {γ R r : ℝ} (hγ : -3 ≤ γ) (hg : γ ≤ 0)
    (hr : 0 < r) (hrR : r ≤ 2 * R) :
    r ^ (γ + 2) ≤ 4 * R ^ 2 + 1 + r⁻¹ := by
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hRsq : 0 ≤ R ^ 2 := sq_nonneg R
  rcases le_total r 1 with h1 | h1
  · have h2 : r ^ (γ + 2) ≤ r ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith)
    rw [Real.rpow_neg_one] at h2
    linarith
  · have h2 : r ^ (γ + 2) ≤ r ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [Real.rpow_two] at h2
    have h3 : r ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hr.le hrR 2
    have h4 : (2 * R) ^ 2 = 4 * R ^ 2 := by ring
    linarith

private lemma gp_norm_le {n : ℕ} (x : Gas n) (hx : energy x = 3 * Count n)
    (i : Idx n) : ‖x i‖ ≤ √(3 * Count n) := by
  have h1 : ‖x i‖ ^ 2 ≤ energy x := by
    unfold energy
    exact Finset.single_le_sum (f := fun k : Idx n => ‖x k‖ ^ 2)
      (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ i)
  rw [hx] at h1
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

private lemma gp_radius_pos (n : ℕ) : 0 < √(3 * Count n) := by
  apply Real.sqrt_pos.mpr
  have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  exact mul_pos (by norm_num) h1

private lemma gp_envelope {n : ℕ} (C a : ℝ) (i j : Idx n)
    (h : MemLp (fun x : Gas n => ‖x i - x j‖⁻¹) 2 (πN n)) :
    MemLp (fun x : Gas n => C * (a + ‖x i - x j‖⁻¹)) 2 (πN n) := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have h0 : MemLp (fun _ : Gas n => a) 2 (πN n) := memLp_const a
  have h1 := h0.add h
  have h2 : MemLp (fun x : Gas n => a + ‖x i - x j‖⁻¹) 2 (πN n) := h1
  exact h2.const_mul C

theorem generator_pass {n : ℕ} {γ : ℝ} (hγ : -3 ≤ γ) (hg : γ ≤ 0)
    (hinv : ∀ i j : Idx n, i ≠ j → MemLp (fun x : Gas n => ‖x i-x j‖⁻¹) 2 (πN n))
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) :
    Tendsto (fun ε => eLpNorm (drift (n := n) γ ε φ - drift γ 0 φ) 2 (πN n))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine dominated_generator γ φ (fun i j hij => shell_distinct i j hij) ?_ hc
  intro i j hij
  obtain ⟨C, hC, hb⟩ := pairQ_dominating hg hc (gp_radius_pos n)
  refine ⟨fun x : Gas n => C * ((4 * √(3 * Count n) ^ 2 + 1) + ‖x i - x j‖⁻¹),
    gp_envelope C _ i j (hinv i j hij), ?_⟩
  filter_upwards [gas_shell n, shell_distinct i j hij] with x hx hne
  intro ε hε
  have hi : ‖x i‖ ≤ √(3 * Count n) := gp_norm_le x hx.1 i
  have hj : ‖x j‖ ≤ √(3 * Count n) := gp_norm_le x hx.1 j
  have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle : ‖x i - x j‖ ≤ 2 * √(3 * Count n) := by
    have h1 := norm_sub_le (x i) (x j)
    linarith
  have h2 := hb (x i) (x j) hi hj hne ε hε
  have h3 := mul_le_mul_of_nonneg_left (gp_rpow_le hγ hg hpos hle) hC.le
  exact h2.trans h3

end Landau
