-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationDefs
public import Landau.ClusterFubini

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

private lemma collapse_line (hu : Window R b B u) (i : I) (hs : 0 < size R)
    (x : I → V) :
    (∫ t : V, collapse R i u (Function.update x i t)) =
      ∫ t : V, u (Function.update x i t) := by
  have hrow (t : V) : row i u (Function.update x i t) = row i u x := by
    have hupd (v : V) :
        Function.update (Function.update x i t) i v = Function.update x i v := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    simp only [row, hupd]
  by_cases hx : ∀ j : I, j ≠ i → ‖x j‖ ≤ R
  · have hmem (t : V) :
        Function.update x i t ∈ Peel.cube R ↔ t ∈ Metric.closedBall (0 : V) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change (∀ j : I, ‖Function.update x i t j‖ ≤ R) ↔ ‖t‖ ≤ R
      constructor
      · intro h
        simpa only [Function.update_self] using h i
      · intro ht j
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using ht
        · rw [Function.update_of_ne hj]
          exact hx j hj
    have heq : (fun t : V => collapse R i u (Function.update x i t)) =
        (Metric.closedBall (0 : V) R).indicator (fun _ : V => row i u x / size R) := by
      funext t
      by_cases ht : t ∈ Metric.closedBall (0 : V) R
      · simp only [collapse, Set.indicator_of_mem ((hmem t).mpr ht),
          Set.indicator_of_mem ht, hrow t]
      · have hout : Function.update x i t ∉ Peel.cube R :=
          mt (hmem t).mp ht
        simp only [collapse, Set.indicator_of_notMem hout, Set.indicator_of_notMem ht]
    rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    change size R * (row i u x / size R) = row i u x
    rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  · have hout (t : V) : Function.update x i t ∉ Peel.cube R := by
      intro h
      apply hx
      intro j hj
      have hj' : ‖Function.update x i t j‖ ≤ R := h j
      rwa [Function.update_of_ne hj] at hj'
    have hu0 (t : V) : u (Function.update x i t) = 0 :=
      hu.vanish _ (hout t)
    have hc0 (t : V) : collapse R i u (Function.update x i t) = 0 := by
      unfold collapse
      exact Set.indicator_of_notMem (hout t) _
    simp only [hc0, hu0]

theorem collapse_mass (hu : Window R b B u) (i : I) (hs : 0 < size R)
    (hi : Integrable u volume) (hi' : Integrable (collapse R i u) volume) :
    (∫ x, collapse R i u x) = ∫ x, u x := by
  apply le_antisymm
  · exact Cluster.replace_coordinate i hi' hi (fun x => (collapse_line hu i hs x).le)
  · exact Cluster.replace_coordinate i hi hi' (fun x => (collapse_line hu i hs x).ge)

end Factorization

end Landau
