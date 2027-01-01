-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

theorem batch_law (hm : ∀ i, Measurable (X i)) (hl : ∀ i, HasLaw (X i) (lawV f) P)
    (hind : iIndepFun X P) (n : ℕ) :
    MeasurePreserving (batch X n) P (sampleLaw n f) := by
  have hinj : Function.Injective (fun i : Idx n => i.val) := by
    intro i j hij
    exact Fin.ext hij
  have hi : iIndepFun (fun i : Idx n => X i.val) P := by
    first
    | exact hind.precomp (fun i : Idx n => i.val) hinj
    | exact hind.precomp hinj
  constructor
  · apply measurable_pi_iff.mpr
    intro i
    exact hm i.val
  · calc
      P.map (batch X n) = Measure.pi (fun i : Idx n => P.map (X i.val)) := by
        first
        | exact hi.map_fun_eq_pi_map (fun i => (hm i.val).aemeasurable)
        | exact hi.map_fun_eq_pi_map (fun i => hm i.val)
      _ = sampleLaw n f := by
        have heq : ∀ j, P.map (X j) = lawV f := fun j => (hl j).map_eq
        simp only [sampleLaw, heq]

end Sample

end Landau
