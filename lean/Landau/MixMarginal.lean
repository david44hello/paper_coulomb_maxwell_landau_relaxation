-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MixStationary
public import Landau.KernelSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma mm_covariance_measurable (n : ℕ) :
    Measurable (covariance (n := n)) := by
  have hcoord (i : Idx n) (a : Fin 3) :
      Continuous (fun x : Gas n => x i a) := by
    let e : V ≃L[ℝ] (Fin 3 → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    have hi : Continuous (fun x : Gas n => x i) := continuous_apply i
    have ha : Continuous (fun z : Fin 3 → ℝ => z a) := continuous_apply a
    exact ha.comp (e.continuous.comp hi)
  change Measurable (fun x : Gas n => fun a b : Fin 3 =>
    (∑ i, x i a * x i b) / Count n)
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  apply Continuous.measurable
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact (hcoord i a).mul (hcoord i b)

private lemma mm_covariance_act {n : ℕ} (U : ParticleOp n)
    (hu : labelOrthogonal U) (x : Gas n) :
    covariance (act U x) = covariance x := by
  exact covariance_eq_of_polarization (act U x) x (act_covariance U hu x)

private lemma mm_restricted_stationary {n : ℕ} (R : Mixing n)
    (hi : ShellInvariance n)
    (B : Set (Matrix (Fin 3) (Fin 3) ℝ)) (hB : MeasurableSet B)
    (g : Gas n → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in covariance ⁻¹' B, avgNN R.kernel g x ∂πN n) =
      ∫⁻ x in covariance ⁻¹' B, g x ∂πN n := by
  let s : Set (Gas n) := covariance ⁻¹' B
  have hs : MeasurableSet s := (mm_covariance_measurable n) hB
  have hstat := (kernel_stationary R hi (s.indicator g) (hg.indicator hs)).2
  rw [lintegral_indicator hs] at hstat
  change (∫⁻ x in s, avgNN R.kernel g x ∂πN n) = ∫⁻ x in s, g x ∂πN n
  rw [← hstat, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he (U : ParticleOp n) (hu : labelOrthogonal U) :
      act U x ∈ s ↔ x ∈ s := by
    change covariance (act U x) ∈ B ↔ covariance x ∈ B
    rw [mm_covariance_act U hu x]
  change s.indicator (avgNN R.kernel g) x =
    ∫⁻ y, s.indicator g y ∂R.μ.map (fun U => act U x)
  rw [lintegral_map (hg.indicator hs) (act_eval_meas x)]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    unfold avgNN Mixing.kernel
    rw [lintegral_map hg (act_eval_meas x)]
    apply lintegral_congr_ae
    filter_upwards [R.support] with U hu
    exact (Set.indicator_of_mem ((he U hu).2 hx) g).symm
  · rw [Set.indicator_of_notMem hx]
    have hz : (fun U : ParticleOp n => s.indicator g (act U x)) =ᵐ[R.μ]
        (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [R.support] with U hu
      exact Set.indicator_of_notMem (mt (he U hu).1 hx) g
    rw [lintegral_congr_ae hz]
    simp

private lemma mm_shift_kernel {n : ℕ} (R : Mixing n)
    {f : Field n} (hf : Continuous f)
    (c : ℝ) (hc : ∀ x ∈ shell n, c ≤ f x) :
    ∀ᵐ x ∂πN n, c ≤ avg R.kernel f x ∧
      ENNReal.ofReal (avg R.kernel f x - c) =
        avgNN R.kernel (fun y => ENNReal.ofReal (f y - c)) x := by
  filter_upwards [kernel_support R] with x hx
  letI : IsProbabilityMeasure (R.kernel x) := kernel_probability R x
  have hfi := kernel_integrable R x f hf
  have hpos : 0 ≤ᵐ[R.kernel x] (fun y => f y - c) := by
    filter_upwards [hx] with y hy
    exact sub_nonneg.mpr (hc y hy.1)
  have heq : avg R.kernel f x - c = ∫ y, f y - c ∂R.kernel x := by
    rw [integral_sub hfi (integrable_const c)]
    simp [avg, integral_const]
  constructor
  · apply sub_nonneg.mp
    rw [heq]
    exact integral_nonneg_of_ae hpos
  · rw [heq]
    exact ofReal_integral_eq_lintegral_ofReal
      (hfi.sub (integrable_const c)) hpos

private lemma mm_shift_integral {n : ℕ} (s : Set (Gas n))
    {f : Field n} (hf : Continuous f)
    (c : ℝ) (hc : ∀ᵐ x ∂πN n, c ≤ f x) :
    (∫ x in s, f x ∂πN n) - (∫ _x in s, c ∂πN n) =
      (∫⁻ x in s, ENNReal.ofReal (f x - c) ∂πN n).toReal := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hfi : Integrable f (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hf 1)
  have hir : Integrable f ((πN n).restrict s) :=
    hfi.mono_measure Measure.restrict_le_self
  have hpos : 0 ≤ᵐ[(πN n).restrict s] (fun x => f x - c) := by
    filter_upwards [ae_restrict_of_ae hc] with x hx
    exact sub_nonneg.mpr hx
  rw [← integral_sub hir (integrable_const c)]
  exact integral_eq_lintegral_of_nonneg_ae hpos
    (hir.sub (integrable_const c)).aestronglyMeasurable

private lemma mm_marginal_integral {n : ℕ} (R : Mixing n)
    (hi : ShellInvariance n) {f : Field n} (hf : Continuous f)
    (hq : Continuous (avg R.kernel f))
    (B : Set (Matrix (Fin 3) (Fin 3) ℝ)) (hB : MeasurableSet B) :
    (∫ x in covariance ⁻¹' B, avg R.kernel f x ∂πN n) =
      ∫ x in covariance ⁻¹' B, f x ∂πN n := by
  let s : Set (Gas n) := covariance ⁻¹' B
  obtain ⟨c, hc⟩ := ((shell_compact n).image hf).bddBelow
  have hlower : ∀ x ∈ shell n, c ≤ f x := by
    intro x hx
    exact hc ⟨x, hx, rfl⟩
  have hfc : ∀ᵐ x ∂πN n, c ≤ f x := by
    filter_upwards [gas_shell n] with x hx
    exact hlower x hx
  have hk := mm_shift_kernel R hf c hlower
  have hqc : ∀ᵐ x ∂πN n, c ≤ avg R.kernel f x := by
    filter_upwards [hk] with x hx
    exact hx.1
  let g : Gas n → ℝ≥0∞ := fun x => ENNReal.ofReal (f x - c)
  have hg : Measurable g := by
    have hcont : Continuous (fun x => f x - c) := hf.sub continuous_const
    exact (ENNReal.continuous_ofReal.comp hcont).measurable
  have he : (∫⁻ x in s, ENNReal.ofReal (avg R.kernel f x - c) ∂πN n) =
      ∫⁻ x in s, ENNReal.ofReal (f x - c) ∂πN n := by
    refine Eq.trans ?_ (mm_restricted_stationary R hi B hB g hg)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hk] with x hx
    exact hx.2
  have ht := (mm_shift_integral s hq c hqc).trans
    ((congrArg ENNReal.toReal he).trans (mm_shift_integral s hf c hfc).symm)
  exact sub_left_inj.mp ht

theorem mixing_marginal {n : ℕ} (R : Mixing n) (htrans : TransitiveLabels n)
    (hi : ShellInvariance n) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Marginal f (avg R.kernel f) := by
  have hq := kernel_smooth R hf
  refine ⟨hq, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨A, ha, rfl⟩ := htrans x hx y hy hxy
    unfold avg
    rw [kernel_same R A ha x]
  · intro B hB
    exact mm_marginal_integral R hi hf.continuous hq.continuous B hB

end Landau
