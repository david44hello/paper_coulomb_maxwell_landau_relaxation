-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

private lemma right_derivative {F : Gas n × ℝ → ℝ}
    (hc : ContDiffAt ℝ 2 F (x,L x))
    (hi : ∀ t, F (x,t) = t - L x) :
    (fderiv ℝ F (x,L x)).comp (ContinuousLinearMap.inr ℝ (Gas n) ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
  let i := ContinuousLinearMap.inr ℝ (Gas n) ℝ
  have hline : HasFDerivAt (fun t : ℝ => (x,t)) i (L x) := by
    have hd : HasFDerivAt i i (L x) := i.hasFDerivAt
    have heq : (fun t : ℝ => (x,t)) = (fun t => (x,(0 : ℝ)) + i t) := by
      funext t
      change (x,t) = (x + 0, 0 + t)
      rw [add_zero, zero_add]
    rw [heq]
    exact hd.const_add (x,(0 : ℝ))
  have hcomp : HasFDerivAt (fun t : ℝ => F (x,t))
      ((fderiv ℝ F (x,L x)).comp i) (L x) :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt.comp (L x) hline
  have hid : HasFDerivAt (fun t : ℝ => F (x,t))
      (ContinuousLinearMap.id ℝ ℝ) (L x) := by
    rw [show (fun t : ℝ => F (x,t)) = (fun t => t - L x) from funext hi]
    exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.sub_const (L x)
  exact hcomp.unique hid

theorem implicit_regular {F : Gas n × ℝ → ℝ}
    (hL : Continuous L)
    (hc : ContDiffAt ℝ 2 F (x,L x))
    (hi : ∀ t, F (x,t) = t - L x)
    (hg : ∀ᶠ y in 𝓝 x, F (y,L y) = 0) :
    ContDiffAt ℝ 2 L x := by
  have hinv :
      ((fderiv ℝ F (x,L x)).comp
        (ContinuousLinearMap.inr ℝ (Gas n) ℝ)).IsInvertible := by
    rw [right_derivative hc hi]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hzero : F (x,L x) = 0 := by
    rw [hi, sub_self]
  have hreg := hc.contDiffAt_implicitFunction hn hinv
  have hiff := hc.eventually_apply_eq_iff_implicitFunction hn hinv
  have hgraph : Tendsto (fun y => (y,L y)) (𝓝 x) (𝓝 (x,L x)) :=
    (continuous_id.prodMk hL).continuousAt
  have heq : hc.implicitFunction hn hinv =ᶠ[𝓝 x] L := by
    filter_upwards [hgraph.eventually hiff, hg] with y hy hyF
    exact hy.mp (hyF.trans hzero.symm)
  first
  | exact hreg.congr_of_eventuallyEq heq
  | exact hreg.congr_of_eventuallyEq heq.symm

end Variation

end Landau
