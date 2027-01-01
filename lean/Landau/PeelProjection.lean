-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelCompact
public import Landau.PeelBulk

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

private lemma avg_le_of_shell (r : Frame A k) (g : Field n) (a : Data A)
    (hB : 0 ≤ B) (hb : ∀ y ∈ shell k, g (fill r a y) ≤ B) :
    avg r g a ≤ B := by
  letI : IsProbabilityMeasure (πN k) := gas_probability k
  unfold avg
  by_cases hi : Integrable (fun y => g (fill r a y)) (πN k)
  · calc
      (∫ y, g (fill r a y) ∂πN k) ≤ ∫ _y, B ∂πN k := by
        apply integral_mono_ae hi (integrable_const B)
        filter_upwards [gas_shell k] with y hy
        exact hb y hy
      _ = B := by simp [integral_const, Measure.real]
  · rw [integral_undef hi]
    exact hB

theorem project (h : Polar r ν) (hc : MarkCut L ψ) (hu : Continuous u)
    (hd : Density (πN n) (squareData u)) :
    let z := fun a => reference k a * avg r (bulk u ψ A) a
    (∃ C, Boxed z C) ∧ Integrable z volume ∧ (∫ a, z a) ≤ 1 ∧
    ∀ a ∉ cube (√(3 * Count n)), z a = 0 := by
  intro z
  obtain ⟨hm, hi, hb⟩ := bulk_data hc hu A
  obtain ⟨havg, heq⟩ := h.formula (bulk u ψ A) hm hi
  obtain ⟨hz, hmass⟩ := h.density havg
  have hs : ∀ a ∉ cube (√(3 * Count n)), z a = 0 := by
    intro a ha
    change reference k a * avg r (bulk u ψ A) a = 0
    rw [ref_support k ha, zero_mul]
  refine ⟨?_, hz, ?_, hs⟩
  · obtain ⟨M, hM, hbound⟩ := r.fill_bound hu
    refine ⟨exp (base (Count n) (Count k) (3 * A.card)) * M,
      (ref_meas k A).mul (r.avg_meas hm), ?_⟩
    intro a
    have ha0 : 0 ≤ avg r (bulk u ψ A) a := by
      unfold avg
      exact integral_nonneg (fun y => (hb (fill r a y)).1)
    refine ⟨mul_nonneg (reference_nonneg k a) ha0, ?_⟩
    by_cases ha : a ∈ cube (√(3 * Count n))
    · have havg_le : avg r (bulk u ψ A) a ≤ M := by
        apply avg_le_of_shell r (bulk u ψ A) a hM
        intro y hy
        exact (hb (fill r a y)).2.trans (hbound a ha y hy)
      exact mul_le_mul (ref_upper r a) havg_le ha0 (exp_pos _).le
    · change z a ≤ exp (base (Count n) (Count k) (3 * A.card)) * M
      rw [hs a ha]
      exact mul_nonneg (exp_pos _).le hM
  · calc
      (∫ a, z a) = ∫ a, avg r (bulk u ψ A) a ∂ν := hmass
      _ = ∫ x, bulk u ψ A x ∂πN n := heq.symm
      _ ≤ ∫ x, squareData u x ∂πN n := by
        apply integral_mono_ae hi (density_integrable hd)
        exact Filter.Eventually.of_forall (fun x => (hb x).2)
      _ = 1 := hd.mass

end Peel

end Landau
