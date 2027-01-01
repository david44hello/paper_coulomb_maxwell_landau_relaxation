-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms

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

theorem score_slice (r : Frame A k) (a : Data A)
    {p : Idx n → Field n} (hp : Factor A p) (f : Field n) :
    avg r (fun x => f x * total A p x) a = avg r f a * total A p (fill r a 0) ∧
    avg r (fun x => markEnergy A x * f x) a = observed a * avg r f a := by
  have ht (y : Gas k) : total A p (fill r a y) = total A p (fill r a 0) := by
    unfold total
    refine Finset.sum_congr rfl ?_
    intro i _
    have he : p i (fill r a y) = p i (fill r a 0) := by
      apply hp.localize
      intro j hj
      simp only [fill, dif_pos hj]
    unfold score
    rw [he]
  unfold avg
  constructor
  · simp only [ht, integral_mul_const]
  · simp only [r.load_fill, integral_const_mul]

end Peel

end Landau
