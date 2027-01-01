-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MollPoint
public import Landau.MollSquare
public import Landau.MollTotal
public import Landau.MollTruncate
public import Landau.MollSmooth
public import Landau.MollLocal
public import Landau.MollFatou
public import Landau.MollEvaluate
public import Landau.MollDerivative
public import Landau.MollTest
public import Landau.MollCut
public import Landau.MollJetEq
public import Landau.MollPlane
public import Landau.MollBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem global_error {f : Gas n → E} (hf : Integrable f (flatVol n))
    (hs : Integrable (sizeSq f) (flatVol n)) {ε : ℝ} (he : 0 < ε) :
    ∃ k, (∫⁻ x, ‖avg k f x - f x‖ₑ ^ 2 ∂flatVol n) ≤ ENNReal.ofReal ε := by
  let w (k : ℕ) (x : Gas n) :=
    2 * (avg k (sizeSq f) x + sizeSq f x) - ‖avg k f x - f x‖^2
  let B (x : Gas n) := 4 * sizeSq f x
  have hw k := gap_total hs (avg_integral hs k).1 hf.aestronglyMeasurable
    (avg_smooth hf.locallyIntegrable k).continuous.aestronglyMeasurable
    (mean_square hf hs k) (avg_integral hs k).2
  have ht : ∀ᵐ x ∂flatVol n, Tendsto (fun k => w k x) atTop (𝓝 (B x)) := by
    filter_upwards [ae_approx hf, ae_approx hs] with x hx hy
    have hh := ((hy.add_const (sizeSq f x)).const_mul 2).sub
      (((hx.sub_const (f x)).norm).pow 2)
    simpa only [w, B, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero,
      show 2 * (sizeSq f x + sizeSq f x) = 4 * sizeSq f x by ring] using hh
  obtain ⟨k,hk⟩ := small_error (fun k => (hw k).1) (fun k => (hw k).2.1)
    (hs.const_mul 4) (fun x => by unfold sizeSq; positivity) ht he
  exact ⟨k, (hw k).2.2.trans_le (ENNReal.ofReal_le_ofReal hk.le)⟩

theorem approximation : SmoothApprox := by
  intro n u G h R ε _ he
  obtain ⟨hf,hs⟩ := trunc_mem h R
  obtain ⟨k,hk⟩ := global_error hf hs he
  obtain ⟨hu,hj⟩ := local_data h
  refine ⟨avg k u, avg_smooth hu k, (local_bound k ?_).trans hk⟩
  intro x hx
  rw [avg_trunc k hx]
  refine jet_eq (avg_map hj k) ?_ ?_ x
  · intro y
    exact avg_map hu k (ContinuousLinearMap.id ℝ ℝ) y
  · intro y i j
    exact (derivative hu k y _).trans (weak_test h k y i j)

end Mollify

end Landau
