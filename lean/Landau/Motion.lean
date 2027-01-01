-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ChartPath
public import Landau.TangentDual

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

/-- A tangent velocity of norm at most one in the centered row space. -/
structure RowMove (x : Row n) (y : ℝ → Row n) (a : Row n) : Prop where
  start : y 0 = x
  speed : HasDerivAt y a 0
  center : ∑ i, a i = 0
  orth : inner ℝ x a = 0
  unit : ‖a‖ ≤ 1

theorem stationary_move (x : Row n) : RowMove x (fun _ => x) 0 :=
  ⟨rfl,hasDerivAt_const _ _,by simp,by simp,by simp⟩

theorem parallel_move {x z a : Row n} {y : ℝ → Row n}
    (hx : ‖x‖ = 1) (hc : ∑ i, x i = 0) (hz : ‖z‖ = 1)
    (ho : inner ℝ x z = 0) (h : RowMove x y a) :
    RowMove z (fun t => align x (y t) z) (-(inner ℝ a z) • x) := by
  refine ⟨?_,align_velocity hx ho h.start h.speed,?_,?_,?_⟩
  · rw [h.start]
    exact align_start ho
  · change (∑ i, -(inner ℝ a z) * x i) = 0
    rw [← Finset.mul_sum,hc,mul_zero]
  · have hzx : inner ℝ z x = 0 := by rw [real_inner_comm]; exact ho
    rw [inner_smul_right,hzx,mul_zero]
  · rw [norm_smul,hx,mul_one,norm_neg,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm a z).trans (by simpa [hz] using h.unit)

def FrameChain (n : ℕ) : Prop :=
  ∀ (C : Spectrum) {u v w a b c : Row n} {u' v' w' : ℝ → Row n},
    RowMove u u' a → RowMove v v' b → RowMove w w' c →
    ∀ f : Field n, ContDiff ℝ ∞ f →
      deriv (fun t => f (assemble C (u' t) (v' t) (w' t))) 0 =
        ∑ i, inner ℝ (sphereGrad f (assemble C u v w) i) (assemble C a b c i)

def UnitArc (n : ℕ) : Prop :=
  ∀ {L : List (Row n)} {x a : Row n}, x ∈ rowSphere L →
    ‖a‖ ≤ 1 → (∑ i, a i) = 0 → inner ℝ a x = 0 → (∀ y ∈ L, inner ℝ a y = 0) →
    let y := fun t : ℝ => direction L (x+t • a)
    RowMove x y a ∧ (∀ t, y t ∈ rowSphere L) ∧ ContDiff ℝ 1 y

end Landau
