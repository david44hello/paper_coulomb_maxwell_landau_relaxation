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

theorem inc_pair (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (ht : MemLp (S t f) 2 (πN n)) :
    increment S t f g = pairing f g - pairing (S t f) g := by
  have hfg : Integrable (fun x => f x * g x) (πN n) :=
    hf.integrable_mul hg
  have htg : Integrable (fun x => S t f x * g x) (πN n) :=
    ht.integrable_mul hg
  unfold increment pairing
  simp only [sub_mul]
  exact integral_sub hfg htg

end TimeStep

end Landau
