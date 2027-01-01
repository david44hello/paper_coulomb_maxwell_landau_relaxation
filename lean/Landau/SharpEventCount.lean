-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma annulus_meas (b d : ℝ) : MeasurableSet (annulus b d) := by
  have hc : Continuous (fun v : V => ‖v‖ ^ 2) := by fun_prop
  change MeasurableSet ((fun v : V => ‖v‖ ^ 2) ⁻¹' Set.Ico b d)
  exact measurableSet_Ico.preimage hc.measurable

theorem hit_bound (n : ℕ) :
    MeasurableSet (hit n) ∧ (πN n).real (hit n) ≤ Count n * area n ∧
    ∀ (e : Equiv.Perm (Idx n)) (x : Gas n), x ∘ e ∈ hit n ↔ x ∈ hit n := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let E : Idx n → Set (Gas n) := fun i => {x | x i ∈ band (Count n)}
  have hb : MeasurableSet (band (Count n)) := by
    unfold band
    exact annulus_meas _ _
  have hE : ∀ i : Idx n, MeasurableSet (E i) := by
    intro i
    have hi : Measurable (fun x : Gas n => x i) := measurable_pi_apply i
    exact hb.preimage hi
  have hhit : hit n = ⋃ i : Idx n, E i := by
    ext x
    simp only [hit, E, mem_setOf_eq, mem_iUnion]
  have harea : ∀ i : Idx n, (πN n).real (E i) = area n := by
    intro i
    have hp := gas_permute (n := n) (Equiv.swap (0 : Idx n) i)
    have hpre :
        (fun x : Gas n => x ∘ Equiv.swap (0 : Idx n) i) ⁻¹' E 0 = E i := by
      ext x
      change x (Equiv.swap (0 : Idx n) i 0) ∈ band (Count n) ↔
        x i ∈ band (Count n)
      rw [Equiv.swap_apply_left]
    have hm : πN n (E i) = πN n (E 0) := by
      rw [← hpre, ← Measure.map_apply hp.measurable (hE 0), hp.map_eq]
    exact congrArg ENNReal.toReal hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hhit]
    exact MeasurableSet.iUnion hE
  · rw [hhit]
    calc
      (πN n).real (⋃ i : Idx n, E i) ≤ ∑ i : Idx n, (πN n).real (E i) := by
        apply measureReal_iUnion_fintype_le <;> intros <;> finiteness
      _ = Count n * area n := by
        simp only [harea, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Idx, Fintype.card_fin, Count]
  · intro e x
    change (∃ i, x (e i) ∈ band (Count n)) ↔ ∃ i, x i ∈ band (Count n)
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨e.symm i, ?_⟩
      rwa [e.apply_symm_apply]

end Sharp

end Landau
