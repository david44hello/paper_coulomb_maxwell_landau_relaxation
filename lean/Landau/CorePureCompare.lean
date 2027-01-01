-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport
public import Landau.CoeffCost

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma tripleD_pair_rotation (f : Field n) :
    tripleD pairDirection f = rotation f := by
  funext i j x
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).injective
  funext k
  exact rotation_speed i j k x f

theorem core_pairing (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    {f : Field n} (hf : ContDiff ℝ 1 f)
    (cost : (squareCost (softCoeff γ ε) (tripleD pairDirection f)).toReal =
      interaction pairDirection (softCoeff γ ε) f f ∧
      squareCost (softCoeff γ ε) (tripleD pairDirection f) ≠ ⊤) :
    (ClosureForm.pure γ ε f).toReal =
      Count n/4 * (2/(Count n*(Count n-1))) * interaction pairDirection (softCoeff γ ε) f f ∧
      ClosureForm.pure γ ε f ≠ ⊤ := by
  have hn : 1 < Count n := by
    unfold Count
    exact_mod_cast (show 1 < n + 2 by omega)
  have ha : 0 ≤ Count n / 4 :=
    div_nonneg (count_pos n).le (by norm_num)
  have hb : 0 ≤ 2 / (Count n * (Count n - 1)) :=
    div_nonneg (by norm_num)
      (mul_nonneg (count_pos n).le (sub_nonneg.mpr hn.le))
  have hp : ClosureForm.pure γ ε f =
      ENNReal.ofReal (Count n / 4) *
        (ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
          squareCost (softCoeff γ ε) (tripleD pairDirection f)) := by
    unfold ClosureForm.pure ellipticCore
    rw [ENNReal.ofReal_zero, zero_mul, add_zero,
      tripleD_pair_rotation f, coeff_cost γ he]
  rw [hp]
  constructor
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
      cost.1, ← mul_assoc]
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top cost.2)

end ClosureForm

end Landau
