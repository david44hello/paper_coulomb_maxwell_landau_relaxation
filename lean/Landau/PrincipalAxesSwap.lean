-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

open MeasureTheory.Measure in
theorem line_ae {g : Gas n → ℝ} (hg : Measurable g)
    (y : Gas n) (h : ∀ x, ∀ᵐ t : ℝ ∂volume, g (drawing x y t) ≠ 0) :
    ∃ t : ℝ, t ≠ 1 ∧ ∀ᵐ x : Gas n ∂volume, g (drawing x y t) ≠ 0 := by
  have hd : Continuous (fun p : Gas n × ℝ => drawing p.1 y p.2) := by
    unfold drawing
    fun_prop
  have hm : MeasurableSet {p : Gas n × ℝ | g (drawing p.1 y p.2) ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (hg.comp hd.measurable)
  have hxt : ∀ᵐ x : Gas n ∂volume, ∀ᵐ t : ℝ ∂volume,
      g (drawing x y t) ≠ 0 :=
    Eventually.of_forall h
  have htx : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Gas n ∂volume,
      g (drawing x y t) ≠ 0 := by
    rw [ae_ae_comm] at hxt
    · exact hxt
    · exact hm
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    simp [ae_iff]
  exact (hne.and htx).exists

end PrincipalAxes

end Landau
