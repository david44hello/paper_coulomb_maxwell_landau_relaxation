-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

private theorem memLp_two_iff_lt_top {X G : Type} [MeasurableSpace X]
    [NormedAddCommGroup G] {μ : Measure X} (g : X → G) :
    MemLp g 2 μ ↔ eLpNorm g 2 μ < ⊤ := by
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  by_cases hg : AEStronglyMeasurable g μ <;>
    simp [MemLp, eLpNorm, inhmgELpNorm, hp, hg]

theorem transport {X E F : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {μ : Measure X} {A : X → E} {B : ℕ → X → E}
    (ha : MemLp A 2 μ) (hb : Tendsto (fun k => eLpNorm (B k - A) 2 μ) atTop (𝓝 0))
    {T : X → E → F} (hc : Continuous (fun p : X × E => T p.1 p.2))
    (hsub : ∀ x a b, T x (a-b) = T x a - T x b)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ∀ p, ‖T x p‖ ≤ C * ‖p‖) :
    MemLp (fun x => T x (A x)) 2 μ ∧
      Tendsto (fun k => eLpNorm ((fun x => T x (B k x)) - fun x => T x (A x)) 2 μ)
        atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  have hCfin : ‖C‖ₑ < ⊤ := by finiteness
  have hmeas (g : X → E) (hg : AEStronglyMeasurable g μ) :
      AEStronglyMeasurable (fun x => T x (g x)) μ := by
    have hpair : AEMeasurable (fun x => (x, g x)) μ :=
      aemeasurable_id.prodMk hg.aemeasurable
    exact (hc.measurable.comp_aemeasurable hpair).aestronglyMeasurable
  have hest (g : X → E) (hg : AEStronglyMeasurable g μ) :
      eLpNorm (fun x => T x (g x)) 2 μ ≤ ‖C‖ₑ * eLpNorm g 2 μ := by
    calc
      _ ≤ eLpNorm (C • (fun x => ‖g x‖)) 2 μ := by
        apply eLpNorm_mono_ae
        · exact hmeas g hg
        · filter_upwards [hbound] with x hx
          simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hC, abs_norm] using hx (g x)
      _ = _ := by
        rw [eLpNorm_const_smul, eLpNorm_norm]
        exact hg
  constructor
  · apply (memLp_two_iff_lt_top _).mpr
    exact lt_of_le_of_lt (hest A ha.aestronglyMeasurable)
      (ENNReal.mul_lt_top hCfin ((memLp_two_iff_lt_top A).mp ha))
  · have hmul : Continuous (fun t : ℝ≥0∞ => ‖C‖ₑ * t) := by
      apply ENNReal.continuous_const_mul
      exact hCfin.ne
    have hlim : Tendsto (fun k => ‖C‖ₑ * eLpNorm (B k - A) 2 μ)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (hmul.tendsto (0 : ℝ≥0∞)).comp hb
    have hfin : ∀ᶠ k in atTop, eLpNorm (B k - A) 2 μ < ⊤ :=
      hb.eventually (gt_mem_nhds ENNReal.zero_lt_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hfin] with k hk
    have hg : MemLp (B k - A) 2 μ :=
      (memLp_two_iff_lt_top _).mpr hk
    have heq : ((fun x => T x (B k x)) - fun x => T x (A x)) =
        (fun x => T x ((B k - A) x)) := by
      funext x
      exact (hsub x (B k x) (A x)).symm
    have h := hest (B k - A) hg.aestronglyMeasurable
    rw [← heq] at h
    exact h

end TraceL2

end Landau
