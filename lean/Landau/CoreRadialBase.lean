-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport
public import Landau.RadialSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma radial_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radial (n := n) f) := by
  have hs (s : Finset (Idx n)) :
      ContDiff ℝ ∞ (fun x : Gas n => ∑ i ∈ s, f (‖x i‖ ^ 2)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hp : ContDiff ℝ ∞ (fun x : Gas n => x i) :=
        (ContinuousLinearMap.proj i : Gas n →L[ℝ] V).contDiff
      have hsq : ContDiff ℝ ∞ (fun x : Gas n => ‖x i‖ ^ 2) :=
        hp.norm_sq (𝕜 := ℝ)
      exact (hf.comp hsq).add ih
  unfold radial
  simp only [div_eq_mul_inv]
  exact (hs Finset.univ).mul contDiff_const

private lemma shell_norm_sq_mem {x : Gas n} (hx : energy x = 3 * Count n)
    (i : Idx n) : ‖x i‖ ^ 2 ∈ Icc (0 : ℝ) (3 * Count n) := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [← hx]
  unfold energy
  exact Finset.single_le_sum (f := fun j : Idx n => ‖x j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private lemma radial_abs_sub_le {f g : ℝ → ℝ} {ε : ℝ}
    {x : Gas n} (hx : energy x = 3 * Count n)
    (h : ∀ t ∈ Icc (0 : ℝ) (3 * Count n), |f t - g t| ≤ ε) :
    |radial f x - radial g x| ≤ ε := by
  unfold radial
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (count_pos n), div_le_iff₀ (count_pos n)]
  calc
    |∑ i, (f (‖x i‖ ^ 2) - g (‖x i‖ ^ 2))| ≤
        ∑ i, |f (‖x i‖ ^ 2) - g (‖x i‖ ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Idx n, ε :=
      Finset.sum_le_sum fun i _ => h _ (shell_norm_sq_mem hx i)
    _ = ε * Count n := by
      simp [Idx, Count, nsmul_eq_mul, mul_comm]

private lemma radial_eLpNorm_le_of_contDiff {f g : ℝ → ℝ} {ε : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 2 g) (he : 0 < ε)
    (h : ∀ t ∈ Icc (0 : ℝ) (3 * Count n), |f t - g t| ≤ ε) :
    eLpNorm (radial (n := n) f - radial g) 2 (πN n) ≤ ENNReal.ofReal ε := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hμ : πN n ≠ 0 := by
    intro hz
    have hu : πN n Set.univ = 1 := measure_univ
    simp [hz] at hu
  have hen : ‖ε‖ₑ = ENNReal.ofReal ε := by
    change (↑‖ε‖₊ : ℝ≥0∞) = ENNReal.ofReal ε
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
      abs_of_pos he]
  have hc : Continuous (radial (n := n) f - radial g) :=
    (radial_contDiff_infty (n := n) hf).continuous.sub
      (radial_smooth (n := n) hg).continuous
  calc
    eLpNorm (radial (n := n) f - radial g) 2 (πN n) ≤
        eLpNorm (fun _ : Gas n => ε) 2 (πN n) := by
      apply eLpNorm_mono_ae
      · exact hc.aestronglyMeasurable
      · filter_upwards [gas_shell n] with x hx
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos he]
        exact radial_abs_sub_le hx.1 h
    _ = ENNReal.ofReal ε := by
      rw [eLpNorm_const] <;> norm_num [hμ, hen]

theorem radial_seq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ψ : ℕ → ℝ → ℝ} (ha : ProfileApprox φ (3*Count n) ψ) :
    (∀ k, ContDiff ℝ ∞ (radial (n := n) (ψ k))) ∧
    Tendsto (fun k => eLpNorm (radial (n := n) (ψ k) - radial φ) 2 (πN n))
      atTop (𝓝 0) := by
  constructor
  · intro k
    exact radial_contDiff_infty (ha.1 k)
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ b from bot_le) hb).elim
    · intro b hb
      obtain ⟨a, ha0, hab⟩ := exists_between hb
      have hfin : a ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hab le_top)
      have he : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hfin
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha.2.1 a.toReal he]
        with k hk
      have hbound : ∀ t ∈ Icc (0 : ℝ) (3 * Count n),
          |ψ k t - φ t| ≤ a.toReal := by
        intro t ht
        simpa only [Real.dist_eq, abs_sub_comm] using (hk t ht).le
      calc
        eLpNorm (radial (n := n) (ψ k) - radial φ) 2 (πN n)
            ≤ ENNReal.ofReal a.toReal :=
          radial_eLpNorm_le_of_contDiff (ha.1 k) hφ he hbound
        _ = a := ENNReal.ofReal_toReal hfin
        _ < b := hab

end ClosureForm

end Landau
