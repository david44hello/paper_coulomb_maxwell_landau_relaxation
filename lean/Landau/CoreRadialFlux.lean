-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport
public import Landau.RadialDirection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private def fluxCoords : V ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private def fluxBase (i j : Idx n) (x : Gas n) : V :=
  (2 / Count n) • cross (x i) (x j)

private lemma fluxBase_cont (i j : Idx n) :
    Continuous (fluxBase i j) := by
  have hc (a : Idx n) (k : Fin 3) :
      Continuous (fun x : Gas n => x a k) := by
    have huv : Continuous (fun x : Gas n => fluxCoords (x a)) :=
      fluxCoords.continuous.comp (continuous_apply a)
    exact (continuous_apply k).comp huv
  have h : Continuous (fun x : Gas n => (cross (x i) (x j)).ofLp) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact ((hc i 1).mul (hc j 2)).sub ((hc i 2).mul (hc j 1))
    · exact ((hc i 2).mul (hc j 0)).sub ((hc i 0).mul (hc j 2))
    · exact ((hc i 0).mul (hc j 1)).sub ((hc i 1).mul (hc j 0))
  have hcross : Continuous (fun x : Gas n => cross (x i) (x j)) :=
    fluxCoords.symm.continuous.comp h
  have hconst : Continuous (fun _ : Gas n => 2 / Count n) :=
    continuous_const
  exact hconst.smul hcross

private lemma radial_flux_formula {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Idx n) (x : Gas n) :
    rotation (radial φ) i j x =
      (deriv φ (‖x i‖^2) - deriv φ (‖x j‖^2)) • fluxBase i j x := by
  ext k
  change rotation (radial φ) i j x k =
    (deriv φ (‖x i‖^2) - deriv φ (‖x j‖^2)) *
      (2 / Count n * cross (x i) (x j) k)
  rw [← rotation_speed]
  change along (pairDirection i j k) (radial φ) x = _
  rw [radial_first hφ]
  ring

private lemma radial_flux_cont {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Idx n) :
    Continuous (rotation (radial φ) i j) := by
  have hd : Continuous (deriv φ) :=
    hφ.continuous_deriv (by decide)
  have hc (a : Idx n) :
      Continuous (fun x : Gas n => deriv φ (‖x a‖^2)) := by
    have hs : Continuous (fun x : Gas n => ‖x a‖^2) := by
      fun_prop
    exact hd.comp hs
  rw [funext (radial_flux_formula hφ i j)]
  exact ((hc i).sub (hc j)).smul (fluxBase_cont i j)

private lemma flux_interval {x : Gas n} (hx : x ∈ shell n) (a : Idx n) :
    ‖x a‖^2 ∈ Icc 0 (3 * Count n) := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [← hx.1]
  unfold energy
  exact Finset.single_le_sum (f := fun b => ‖x b‖^2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a)

private lemma flux_coeff_bound {a b c d δ : ℝ}
    (hi : ‖a - c‖ ≤ δ) (hj : ‖b - d‖ ≤ δ) :
    ‖(a - b) - (c - d)‖ ≤ δ + δ := by
  rw [show (a - b) - (c - d) = (a - c) - (b - d) by ring]
  exact (norm_sub_le _ _).trans (add_le_add hi hj)

private lemma flux_eLpNorm_bound {f : Gas n → V} {r : ℝ}
    (hm : AEStronglyMeasurable f (πN n))
    (hf : ∀ᵐ x ∂πN n, ‖f x‖ ≤ r) :
    eLpNorm f 2 (πN n) ≤ ENNReal.ofReal r := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  simpa using (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hm hf)

theorem radial_flux_seq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ψ : ℕ → ℝ → ℝ} (ha : ProfileApprox φ (3*Count n) ψ) (i j : Idx n) :
    MemLp (rotation (radial φ) i j) 2 (πN n) ∧
    Tendsto (fun k => eLpNorm (rotation (radial (ψ k)) i j - rotation (radial φ) i j)
      2 (πN n)) atTop (𝓝 0) := by
  refine ⟨shell_bounded (radial_flux_cont hφ i j) 2, ?_⟩
  obtain ⟨B, hB⟩ := (shell_compact n).exists_bound_of_continuousOn
    (fluxBase_cont i j).continuousOn
  let C : ℝ := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hψ (k : ℕ) : ContDiff ℝ 2 (ψ k) :=
    (ha.1 k).of_le (by first | decide | simp)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha0
    exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ a from bot_le) ha0).elim
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    have hct : c ≠ ⊤ := ne_top_of_lt hcb
    have he : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
    let δ := c.toReal / (2 * C)
    have hδ : 0 < δ := div_pos he (by positivity)
    have hu := (Metric.tendstoUniformlyOn_iff.mp ha.2.2) δ hδ
    filter_upwards [hu] with k hk
    have hpoint : ∀ᵐ x ∂πN n,
        ‖(rotation (radial (ψ k)) i j - rotation (radial φ) i j) x‖ ≤
          c.toReal := by
      filter_upwards [gas_shell n] with x hx
      have hxs : x ∈ shell n := hx
      have hd (a : Idx n) :
          ‖deriv (ψ k) (‖x a‖^2) - deriv φ (‖x a‖^2)‖ ≤ δ := by
        have hh := hk (‖x a‖^2) (flux_interval hxs a)
        rw [dist_eq_norm] at hh
        first
        | exact hh.le
        | rw [norm_sub_rev]
          exact hh.le
      have hbase : ‖fluxBase i j x‖ ≤ C :=
        (hB x hxs).trans (le_max_right 1 B)
      rw [Pi.sub_apply, radial_flux_formula (hψ k) i j x,
        radial_flux_formula hφ i j x, ← sub_smul, norm_smul]
      calc
        _ ≤ (δ + δ) * C :=
          mul_le_mul (flux_coeff_bound (hd i) (hd j)) hbase
            (norm_nonneg _) (add_nonneg hδ.le hδ.le)
        _ = δ * (2 * C) := by ring
        _ = c.toReal := by
          exact div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * C))
    have hm : AEStronglyMeasurable
        (rotation (radial (ψ k)) i j - rotation (radial φ) i j) (πN n) :=
      ((radial_flux_cont (hψ k) i j).sub
        (radial_flux_cont hφ i j)).measurable.aestronglyMeasurable
    calc
      eLpNorm (rotation (radial (ψ k)) i j - rotation (radial φ) i j)
          2 (πN n) ≤ ENNReal.ofReal c.toReal :=
        flux_eLpNorm_bound hm hpoint
      _ = c := ENNReal.ofReal_toReal hct
      _ < b := hcb

end ClosureForm

end Landau
