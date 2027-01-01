-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterVectorSingle
public import Landau.ClusterReferenceUpper
public import Landau.ClusterReferenceLower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

def bulkBase (N : ℝ) := exp (Peel.base N (N-1) 3)

def bulkDensity (n : ℕ) (v : V) :=
  if ‖v‖^2 + ‖v‖^2/(Count n-1) < 3*Count n then
    exp (Peel.base (Count n) (Count n-1) 3 + (Peel.dim n-5)/2 *
      log (1 - (‖v‖^2 + ‖v‖^2/(Count n-1))/(3 * Count n))) else 0

theorem bulk_mass (proj : ProjectionLaw) (hn : 4 ≤ n) :
    Integrable (bulkDensity n) volume ∧ (∫ v, bulkDensity n v) = 1 := by
  letI := gas_probability n
  have h : (∫ v, bulkDensity n v) = 1 := by
    simpa only [bulkDensity,mul_one, integral_const,probReal_univ,one_smul] using
      (singleton_projection proj hn 0 (fun _ => 1) measurable_const (integrable_const _)).symm
  refine ⟨?_,h⟩
  by_contra hx
  rw [integral_undef hx] at h
  exact zero_ne_one h

theorem bulk_lower (hn : 4 ≤ n) {v : V} (hv : ‖v‖ ≤ 1) :
    bulkBase (Count n) * exp (-2) ≤ bulkDensity n v := by
  have hN : 6 ≤ Count n := by unfold Count; norm_cast; omega
  obtain ⟨hh,hl⟩ := single_lower hN (sq_nonneg ‖v‖) (by nlinarith [norm_nonneg v])
  rw [bulkDensity,ite_eq_left hh,bulkBase,← Real.exp_add, Real.exp_le_exp]
  refine add_le_add le_rfl ?_
  unfold Peel.dim
  linarith only [hl]

theorem bulk_upper (hn : 4 ≤ n) (v : V) :
    bulkDensity n v ≤ bulkBase (Count n) * exp (-‖v‖^2 / 4) := by
  have hN : 6 ≤ Count n := by unfold Count; norm_cast; omega
  unfold bulkDensity bulkBase
  split
  next h =>
    rw [← Real.exp_add,Real.exp_le_exp]
    refine add_le_add le_rfl ?_
    unfold Peel.dim
    linarith only [single_upper hN (sq_nonneg ‖v‖) h]
  · positivity

end Cluster

end Landau
