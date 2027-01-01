-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

theorem row_bounds (hu : Window R b B u) (i : I) (x : I → V) :
    Integrable (fun t : V => u (Function.update x i t)) volume ∧
    (x ∈ Peel.cube R → row i u x ∈ Icc (b*size R) (B*size R)) := by
  let D : Set V := Metric.closedBall (0 : V) R
  have hcompact : IsCompact D := isCompact_closedBall (0 : V) R
  have hD : MeasurableSet D := hcompact.isClosed.measurableSet
  have hfin : volume D ≠ ⊤ := hcompact.measure_lt_top.ne
  have hmem (t : V) : t ∈ D ↔ ‖t‖ ≤ R := by
    simp only [D, Metric.mem_closedBall, dist_zero_right]
  have hzero : (0 : I → V) ∈ Peel.cube R := by
    intro j
    simpa only [Pi.zero_apply, norm_zero] using hu.positive.le
  have hB : 0 < B :=
    hu.lower.trans_le ((hu.bounded 0 hzero).1.trans (hu.bounded 0 hzero).2)
  have hupdate : Measurable (fun t : V => Function.update x i t) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hj]
      exact measurable_const
  have hm : Measurable (fun t : V => u (Function.update x i t)) :=
    hu.meas.comp hupdate
  have hoff (t : V) (ht : t ∉ D) : u (Function.update x i t) = 0 := by
    apply hu.vanish
    intro hy
    apply ht
    apply (hmem t).mpr
    simpa only [Function.update_self] using hy i
  have hbound (t : V) :
      0 ≤ u (Function.update x i t) ∧
      u (Function.update x i t) ≤ D.indicator (fun _ : V => B) t := by
    by_cases ht : t ∈ D
    · rw [Set.indicator_of_mem ht]
      by_cases hy : Function.update x i t ∈ Peel.cube R
      · exact ⟨hu.lower.le.trans (hu.bounded _ hy).1, (hu.bounded _ hy).2⟩
      · rw [hu.vanish _ hy]
        exact ⟨le_rfl, hB.le⟩
    · rw [Set.indicator_of_notMem ht, hoff t ht]
      exact ⟨le_rfl, le_rfl⟩
  have hInt (c : ℝ) :
      Integrable (D.indicator (fun _ : V => c)) volume := by
    rw [integrable_indicator_iff hD]
    exact integrableOn_const hfin
  have hcalc (c : ℝ) :
      (∫ t : V, D.indicator (fun _ : V => c) t) = c * size R := by
    rw [integral_indicator hD, setIntegral_const, smul_eq_mul]
    exact mul_comm _ _
  have hi : Integrable (fun t : V => u (Function.update x i t)) volume := by
    refine (hInt B).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound t).1]
    exact (hbound t).2
  refine ⟨hi, ?_⟩
  intro hx
  have hlower :
      D.indicator (fun _ : V => b) ≤ (fun t : V => u (Function.update x i t)) := by
    intro t
    by_cases ht : t ∈ D
    · rw [Set.indicator_of_mem ht]
      have hy : Function.update x i t ∈ Peel.cube R := by
        intro j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact (hmem t).mp ht
        · rw [Function.update_of_ne hj]
          exact hx j
      exact (hu.bounded _ hy).1
    · rw [Set.indicator_of_notMem ht]
      exact (hbound t).1
  refine ⟨?_, ?_⟩
  · rw [← hcalc b]
    exact integral_mono (hInt b) hi hlower
  · rw [← hcalc B]
    exact integral_mono hi (hInt B) (fun t => (hbound t).2)

end Factorization

end Landau
