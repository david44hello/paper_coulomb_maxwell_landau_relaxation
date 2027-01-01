-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRawConstant
public import Landau.PeelBulk
public import Landau.MarkMaskSmooth
public import Landau.PeelDerivative

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

theorem bulk_identify (hc : MarkCut L ψ) (r : Frame A k) (a : Data A)
    (hu : ContDiff ℝ ∞ u) (ha : observed a ≤ 3/2 * Count n) :
    rawH (bulk u ψ A ∘ fill r a) =
      fastWeight ψ A (fill r a 0) * rawH (squareData (slowField u ψ A ∘ fill r a)) := by
  let g : Field k := squareData (slowField u ψ A ∘ fill r a)
  have hs : Continuous (slowField u ψ A) :=
    hu.continuous.mul (slow_smooth hc A).continuous
  have hg : Continuous g :=
    (hs.comp (r.fill_smooth a).continuous).pow 2
  have hi : Integrable g (πN k) :=
    memLp_one_iff_integrable.mp (shell_bounded hg 1)
  have hn : ∀ y, 0 ≤ g y := by
    intro y
    exact sq_nonneg (slowField u ψ A (fill r a y))
  have hh : FiniteH (πN k) g := by
    have hlog : Continuous (fun y => g y * log (g y)) :=
      Real.continuous_mul_log.comp hg
    exact memLp_one_iff_integrable.mp (shell_bounded hlog 1)
  have heq : bulk u ψ A ∘ fill r a =
      fun y => fastWeight ψ A (fill r a 0) * g y := by
    funext y
    exact bulk_slice r u ψ a ha y
  rw [heq]
  exact rawH_mul (bulk_weight hc A (fill r a 0)).1 hi hn hh

end Peel

end Landau
