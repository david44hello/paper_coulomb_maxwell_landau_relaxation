-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem energy_congr (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hg : MemLp g 2 (πN n)) (he : f =ᵐ[πN n] g) : Q f = Q g := by
  rw [hs.quadratic f hf, hs.quadratic g hg]
  apply iSup_congr
  intro r
  have hi : (∫ x, (f x - S r.val f x) * f x ∂πN n) =
      ∫ x, (g x - S r.val g x) * g x ∂πN n := by
    apply integral_congr_ae
    filter_upwards [he, hs.respects r.val r.property.le f g he] with x hx hS
    exact congrArg₂ (fun a b : ℝ => (a - b) * a) hx hS
  rw [hi]

end TimeStep

end Landau
