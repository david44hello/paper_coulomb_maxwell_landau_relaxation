-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem small_error {μ : Measure (Gas n)} {w : ℕ → Field n} {B : Field n}
    (hw : ∀ k, Integrable (w k) μ) (hp : ∀ k x, 0 ≤ w k x)
    (hb : Integrable B μ) (hn : ∀ x, 0 ≤ B x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => w k x) atTop (𝓝 (B x)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ k, (∫ x, B x ∂μ) - (∫ x, w k x ∂μ) < ε := by
  by_contra hno
  have hgap : ∀ k, ε ≤ (∫ x, B x ∂μ) - (∫ x, w k x ∂μ) :=
    fun k => not_lt.mp (fun hlt => hno ⟨k, hlt⟩)
  have hzero : 0 ≤ ∫ x, w 0 x ∂μ := integral_nonneg (fun x => hp 0 x)
  have hd : 0 ≤ (∫ x, B x ∂μ) - ε := by
    have hfirst := hgap 0
    linarith
  have hwint : ∀ k, (∫⁻ x, ENNReal.ofReal (w k x) ∂μ) =
      ENNReal.ofReal (∫ x, w k x ∂μ) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hw k)
      (Filter.Eventually.of_forall (fun x => hp k x))).symm
  have hbint : ENNReal.ofReal (∫ x, B x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (B x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hb
      (Filter.Eventually.of_forall (fun x => hn x))
  have hlim : ∀ᵐ x ∂μ, ENNReal.ofReal (B x) =
      liminf (fun k => ENNReal.ofReal (w k x)) atTop := by
    filter_upwards [ht] with x hx
    exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  have hfatou : (∫⁻ x, liminf (fun k => ENNReal.ofReal (w k x)) atTop ∂μ) ≤
      liminf (fun k => ∫⁻ x, ENNReal.ofReal (w k x) ∂μ) atTop :=
    lintegral_liminf_le' (fun k => (hw k).aemeasurable.ennreal_ofReal)
  have hupper : ∀ k, (∫⁻ x, ENNReal.ofReal (w k x) ∂μ) ≤
      ENNReal.ofReal ((∫ x, B x ∂μ) - ε) := by
    intro k
    rw [hwint k]
    apply ENNReal.ofReal_le_ofReal
    have hstep := hgap k
    linarith
  have hlow : liminf (fun k => ∫⁻ x, ENNReal.ofReal (w k x) ∂μ) atTop ≤
      ENNReal.ofReal ((∫ x, B x ∂μ) - ε) :=
    liminf_le_of_frequently_le'
      (Filter.Eventually.of_forall hupper).frequently
  have hfinal : ENNReal.ofReal (∫ x, B x ∂μ) ≤
      ENNReal.ofReal ((∫ x, B x ∂μ) - ε) := by
    rw [hbint, lintegral_congr_ae hlim]
    exact hfatou.trans hlow
  have hreal : (∫ x, B x ∂μ) ≤ (∫ x, B x ∂μ) - ε :=
    (ENNReal.ofReal_le_ofReal_iff hd).mp hfinal
  linarith

end Mollify

end Landau
