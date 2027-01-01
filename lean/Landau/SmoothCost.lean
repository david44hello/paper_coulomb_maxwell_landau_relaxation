-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Closed
public import Landau.FixedPair
public import Landau.ReducedIntegral

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma sc_cross_sq (z w : V) :
    ‖cross z w‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
  have h0 : cross z w 0 = z 1 * w 2 - z 2 * w 1 := by
    first | rfl | simp [cross, cross_apply]
  have h1 : cross z w 1 = z 2 * w 0 - z 0 * w 2 := by
    first | rfl | simp [cross, cross_apply]
  have h2 : cross z w 2 = z 0 * w 1 - z 1 * w 0 := by
    first | rfl | simp [cross, cross_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2]
  nlinarith [sq_nonneg (z 0 * w 0 + z 1 * w 1 + z 2 * w 2)]

private lemma sc_power {s a : ℝ} (hs : 0 < s) (h1 : -1 ≤ a) (h2 : a ≤ 1) :
    s ^ a ≤ s⁻¹ + s := by
  have hi : 0 < s⁻¹ := by positivity
  rcases le_total s 1 with hle | hle
  · have hp := Real.rpow_le_rpow_of_exponent_ge hs hle h1
    rw [Real.rpow_neg_one] at hp
    linarith
  · have hp := Real.rpow_le_rpow_of_exponent_le hle h2
    rw [Real.rpow_one] at hp
    linarith

private lemma sc_point {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) {z : V} (hz : z ≠ 0)
    (w : V) :
    pairWeight γ z * ENNReal.ofReal (‖cross z w‖ ^ 2) ≤
      ENNReal.ofReal (((‖z‖⁻¹) ^ 2 + ‖z‖ ^ 2) * ‖w‖ ^ 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs : 0 < ‖z‖ ^ 2 := by positivity
  have hp : 0 ≤ (‖z‖ ^ 2) ^ (γ / 2) := Real.rpow_nonneg hs.le _
  have hpow : (‖z‖ ^ 2) ^ (γ / 2 + 1) ≤ (‖z‖ ^ 2)⁻¹ + ‖z‖ ^ 2 :=
    sc_power hs (by linarith) (by linarith)
  have hmain : (‖z‖ ^ 2) ^ (γ / 2) * ‖cross z w‖ ^ 2 ≤
      ((‖z‖⁻¹) ^ 2 + ‖z‖ ^ 2) * ‖w‖ ^ 2 := by
    calc (‖z‖ ^ 2) ^ (γ / 2) * ‖cross z w‖ ^ 2
        ≤ (‖z‖ ^ 2) ^ (γ / 2) * (‖z‖ ^ 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sc_cross_sq z w) hp
      _ = (‖z‖ ^ 2) ^ (γ / 2 + 1) * ‖w‖ ^ 2 := by
          rw [Real.rpow_add_one hs.ne']
          exact (mul_assoc _ _ _).symm
      _ ≤ ((‖z‖ ^ 2)⁻¹ + ‖z‖ ^ 2) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = ((‖z‖⁻¹) ^ 2 + ‖z‖ ^ 2) * ‖w‖ ^ 2 := by
          rw [inv_pow]
  unfold pairWeight
  rw [ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal hmain

private lemma sc_diag {n : ℕ} (γ : ℝ) (f : Field n) {i j : Idx n} (hij : i = j) :
    (∫⁻ x, pairWeight γ (x i - x j) *
      ENNReal.ofReal (‖rotation f i j x‖ ^ 2) ∂πN n) = 0 := by
  have hz : ∀ x : Gas n, ENNReal.ofReal (‖rotation f i j x‖ ^ 2) = 0 := by
    intro x
    have hx : ‖cross (x i - x j) (grad f x i - grad f x j)‖ ^ 2 ≤ 0 := by
      have hb := sc_cross_sq (x i - x j) (grad f x i - grad f x j)
      have he : ‖x i - x j‖ ^ 2 * ‖grad f x i - grad f x j‖ ^ 2 = 0 := by
        simp [hij]
      exact hb.trans he.le
    exact ENNReal.ofReal_eq_zero.mpr hx
  simp only [hz, mul_zero, lintegral_zero]

private lemma sc_off {n : ℕ} {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    {i j : Idx n} (hij : i ≠ j)
    (hinv : MemLp (fun x : Gas n => ‖x i - x j‖⁻¹) 2 (πN n))
    {f : Field n} (hf : ContDiff ℝ ∞ f) :
    (∫⁻ x, pairWeight γ (x i - x j) *
      ENNReal.ofReal (‖rotation f i j x‖ ^ 2) ∂πN n) < ⊤ := by
  have hi : Continuous (fun x : Gas n => grad f x i) :=
    (continuous_apply i).comp (grad_continuous hf)
  have hj : Continuous (fun x : Gas n => grad f x j) :=
    (continuous_apply j).comp (grad_continuous hf)
  have hcont : Continuous (fun x : Gas n => grad f x i - grad f x j) := hi.sub hj
  obtain ⟨C, hC⟩ := (shell_compact n).exists_bound_of_continuousOn hcont.continuousOn
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have hsum : Integrable
      (fun x : Gas n => (‖x i - x j‖⁻¹) ^ 2 + 6 * Count n) (πN n) :=
    hinv.integrable_sq.add (integrable_const (6 * Count n))
  have hint : Integrable
      (fun x : Gas n => ((‖x i - x j‖⁻¹) ^ 2 + 6 * Count n) * C ^ 2) (πN n) :=
    hsum.mul_const (C ^ 2)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
  filter_upwards [shell_distinct i j hij, gas_shell n] with x hx hs
  have hz : x i - x j ≠ 0 := sub_ne_zero.mpr hx
  have hm : x ∈ shell n := hs
  have hw : ‖grad f x i - grad f x j‖ ≤ C := hC x hm
  have hw2 : ‖grad f x i - grad f x j‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hd : ‖x i - x j‖ ^ 2 ≤ 6 * Count n := diameter_sq hs.1 i j
  have hN : 0 < Count n := count_pos n
  have hreal : ((‖x i - x j‖⁻¹) ^ 2 + ‖x i - x j‖ ^ 2) *
        ‖grad f x i - grad f x j‖ ^ 2 ≤
      ((‖x i - x j‖⁻¹) ^ 2 + 6 * Count n) * C ^ 2 := by
    refine mul_le_mul (by linarith) hw2 (sq_nonneg _) ?_
    exact add_nonneg (sq_nonneg _) (by linarith)
  have hp := sc_point hγ hg hz (grad f x i - grad f x j)
  exact hp.trans (ENNReal.ofReal_le_ofReal hreal)

private lemma sc_cost {n : ℕ} {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    (hinv : ∀ i j : Idx n, i ≠ j → MemLp (fun x : Gas n => ‖x i-x j‖⁻¹) 2 (πN n))
    {f : Field n} (hf : ContDiff ℝ ∞ f) : cost γ (rotation f) < ⊤ := by
  unfold cost
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  refine ENNReal.sum_lt_top.mpr fun j _ => ?_
  by_cases hij : i = j
  · rw [sc_diag γ f hij]
    simp
  · exact sc_off hγ hg hij (hinv i j hij) hf

theorem finite_smooth_cost {n : ℕ} {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    (hinv : ∀ i j : Idx n, i ≠ j → MemLp (fun x : Gas n => ‖x i-x j‖⁻¹) 2 (πN n))
    {f : Field n} (hf : ContDiff ℝ ∞ f) : form γ f ≠ ⊤ := by
  have hle : (⨅ g : {G : Flux n // InGraph f G}, cost γ g.val) ≤
      cost γ (rotation f) :=
    iInf_le (fun g : {G : Flux n // InGraph f G} => cost γ g.val)
      ⟨rotation f, smooth_in_graph hf⟩
  unfold form
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_of_lt (lt_of_le_of_lt hle (sc_cost hγ hg hinv hf)))

end Landau
