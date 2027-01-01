-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- Each coordinate row depends smoothly on the gas configuration. -/
private lemma rowMatrix_smooth (n : ℕ) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => rowMatrix p.2 k) := by
  have hgas : ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => p.2) := contDiff_snd
  refine contDiff_euclidean.mpr fun j => ?_
  have hparticle : ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => p.2 j) :=
    contDiff_pi.mp hgas j
  have hcoord : ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => p.2 j k) :=
    contDiff_euclidean.mp hparticle k
  exact hcoord

/-- Each scalar coordinate of the action is smooth in the pair. -/
private lemma act_coordinate_smooth (n : ℕ) (i : Idx n) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => p.1 (rowMatrix p.2 k) i) := by
  have hop : ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => p.1) := contDiff_fst
  have happly : ContDiff ℝ ∞
      (fun p : ParticleOp n × Gas n => p.1 (rowMatrix p.2 k)) :=
    hop.clm_apply (rowMatrix_smooth n k)
  exact contDiff_euclidean.mp happly i

theorem act_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ParticleOp n × Gas n => act p.1 p.2) := by
  refine contDiff_pi.mpr fun i => ?_
  refine contDiff_euclidean.mpr fun k => ?_
  exact act_coordinate_smooth n i k

end Landau
