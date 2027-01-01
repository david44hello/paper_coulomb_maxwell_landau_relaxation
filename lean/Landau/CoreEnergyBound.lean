-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

theorem supporting (Y : Directions n) (w : Coeffs n)
    {f g v : Field n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ ∞ v)
    (gen : weakSquare Y w a b f g)
    (ineq : interaction Y w f f ≤ interaction Y w v v - 2 * interaction Y w f (v-f)) :
    a*b*interaction Y w f f ≤ a*b*interaction Y w v v +
      2 * (∫ x, g x * (v x - f x) ∂πN n) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by first | decide | simp)
  have htest : (∫ x, g x * (v x - f x) ∂πN n) =
      -(a*b) * interaction Y w f (v-f) :=
    gen.2 (v-f) (hv1.sub hf)
  rw [htest]
  calc
    a*b*interaction Y w f f ≤
        a*b*(interaction Y w v v - 2 * interaction Y w f (v-f)) :=
      mul_le_mul_of_nonneg_left ineq (mul_pos ha hb).le
    _ = a*b*interaction Y w v v +
        2 * (-(a*b) * interaction Y w f (v-f)) := by ring

end ClosureForm

end Landau
