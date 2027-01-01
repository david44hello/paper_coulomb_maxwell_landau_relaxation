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

theorem determinant (p q t u v w X Y Z : ℝ)
    (hn : ¬(X = 0 ∧ Y = 0 ∧ Z = 0))
    (h0 : p*X = u*Y + v*Z)
    (h1 : q*Y = u*X + w*Z)
    (h2 : t*Z = v*X + w*Y) :
    p*(q*t-w^2) = u^2*t + v^2*q + 2*u*v*w := by
  let D := p*(q*t-w^2) - (u^2*t + v^2*q + 2*u*v*w)
  have hX : D * X = 0 := by
    unfold D
    linear_combination
      (q*t-w^2)*h0 + (u*t+v*w)*h1 + (v*q+u*w)*h2
  have hY : D * Y = 0 := by
    unfold D
    linear_combination
      (u*t+v*w)*h0 + (p*t-v^2)*h1 + (p*w+u*v)*h2
  have hZ : D * Z = 0 := by
    unfold D
    linear_combination
      (v*q+u*w)*h0 + (p*w+u*v)*h1 + (p*q-u^2)*h2
  apply sub_eq_zero.mp
  change D = 0
  by_contra hD
  exact hn ⟨(mul_eq_zero.mp hX).resolve_left hD,
    (mul_eq_zero.mp hY).resolve_left hD,
    (mul_eq_zero.mp hZ).resolve_left hD⟩

end Variation

end Landau
