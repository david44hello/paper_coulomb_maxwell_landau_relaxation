-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Coordinates of a differentiable curve of rows are differentiable. -/
private theorem fd_coord {n : ℕ} {x : ℝ → Row n} {y : Row n}
    (hx : HasDerivAt x y 0) (i : Idx n) :
    HasDerivAt (fun t => x t i) (y i) 0 := by
  have h : HasFDerivAt (fun z : Row n => z i)
      (EuclideanSpace.proj i : Row n →L[ℝ] ℝ) (x 0) :=
    (EuclideanSpace.proj i : Row n →L[ℝ] ℝ).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := x) (0 : ℝ) h hx

/-- One summand of the assembly: a constant times a coordinate times a fixed vector. -/
private theorem fd_term {n : ℕ} {x : ℝ → Row n} {y : Row n}
    (hx : HasDerivAt x y 0) (i : Idx n) (k : ℝ) (e : V) :
    HasDerivAt (fun t => (k * x t i) • e) ((k * y i) • e) 0 :=
  ((fd_coord hx i).const_mul k).smul_const e

theorem assembly_derivative {n : ℕ} (C : Spectrum) {u v w : ℝ → Row n} {a b c : Row n}
    (hu : HasDerivAt u a 0) (hv : HasDerivAt v b 0) (hw : HasDerivAt w c 0) :
    HasDerivAt (fun t => assemble C (u t) (v t) (w t)) (assemble C a b c) 0 := by
  refine hasDerivAt_pi.2 (fun i => ?_)
  have h0 := fd_term hu i (√(Count n * C.first)) (C.e 0)
  have h1 := fd_term hv i (√(Count n * C.second)) (C.e 1)
  have h2 := fd_term hw i (√(Count n * C.third)) (C.e 2)
  change HasDerivAt
    (fun t => (√(Count n * C.first) * u t i) • C.e 0 +
      (√(Count n * C.second) * v t i) • C.e 1 + (√(Count n * C.third) * w t i) • C.e 2)
    ((√(Count n * C.first) * a i) • C.e 0 +
      (√(Count n * C.second) * b i) • C.e 1 + (√(Count n * C.third) * c i) • C.e 2) 0
  exact (h0.add h1).add h2

end Landau
