-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem centerRow_continuous {n : ℕ} :
    Continuous (centerRow (n := n)) := by
  let e : Row n ≃L[ℝ] (Idx n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx n => ℝ)
  have hcoord (i : Idx n) : Continuous (fun x : Row n => x i) :=
    (continuous_apply i : Continuous (fun y : Idx n → ℝ => y i)).comp e.continuous
  have hsum : Continuous (fun x : Row n => ∑ j, x j) := by
    exact continuous_finsetSum _ (fun j _ => hcoord j)
  have hp : Continuous (fun x : Row n =>
      fun i : Idx n => x i - (∑ j, x j) / Count n) := by
    exact continuous_pi fun i => (hcoord i).sub (hsum.div_const (Count n))
  exact e.symm.continuous.comp hp

private def rowCorrection {n : ℕ} (L : List (Row n)) : Row n →ₗ[ℝ] Row n where
  toFun x := (L.map fun a => inner ℝ a x • a).sum
  map_add' x y := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, inner_add_right, add_smul]
      abel
  map_smul' c x := by
    change (L.map fun a => inner ℝ a (c • x) • a).sum =
      c • (L.map fun a => inner ℝ a x • a).sum
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, inner_smul_right, mul_smul, smul_add]

private theorem remaining_continuous {n : ℕ} (L : List (Row n)) :
    Continuous (remaining L) := by
  have hc : Continuous (centerRow (n := n)) := centerRow_continuous
  exact hc.sub ((rowCorrection L).continuous_of_finiteDimensional.comp hc)

theorem row_measurable {n : ℕ} (L : List (Row n)) :
    Measurable (direction L) := by
  have hm : Measurable (remaining L) := (remaining_continuous L).measurable
  exact hm.norm.inv.smul hm

theorem row_probability {n : ℕ} (L : List (Row n)) :
    IsProbabilityMeasure (rowLaw L) := by
  constructor
  unfold rowLaw
  rw [Measure.map_apply (row_measurable L) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem spectrum_bounds (C : Spectrum) :
    1 ≤ C.first ∧ C.second < 3/2 ∧ 0 < C.u ∧ C.u ≤ 2/3 ∧
    C.second + C.third = 3*C.u ∧
    1 ≤ C.first + C.second ∧ 1 ≤ C.first+C.third := by
  obtain ⟨h₁, h₂⟩ := C.ordered
  have h₃ := C.full
  have ht := C.trace
  unfold Spectrum.u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Landau
