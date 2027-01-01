-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.JointRows

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory
variable {n : ℕ}

abbrev RowTriple (n : ℕ) := Row n × Row n × Row n

def realizeRows (x : RowTriple n) : RowTriple n :=
  let u := x.1
  let v := direction [u] x.2.1
  (u,v,direction [u,v] x.2.2)

def tripleLaw (n : ℕ) : Measure (RowTriple n) :=
  ((rowLaw []).prod ((stdGaussian (Row n)).prod (stdGaussian (Row n)))).map realizeRows

set_option maxHeartbeats 600000 in
theorem realize_meas (n : ℕ) : Measurable (realizeRows (n := n)) := by
  have h₁ : Measurable (fun x : RowTriple n => (x.1,x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hv := direction_pair_measurable.comp h₁
  unfold Function.comp at hv
  change Measurable (fun x : RowTriple n => direction [x.1] x.2.1) at hv
  have h₂ : Measurable (fun x : RowTriple n => ((x.1,direction [x.1] x.2.1),x.2.2)) :=
    (measurable_fst.prodMk hv).prodMk measurable_snd.snd
  have hw := direction_triple_measurable.comp h₂
  unfold Function.comp at hw
  change Measurable (fun x : RowTriple n => direction [x.1,direction [x.1] x.2.1] x.2.2) at hw
  have hh := (measurable_fst (α := Row n) (β := Row n × Row n)).prodMk (hv.prodMk hw)
  exact hh

theorem triple_probability (n : ℕ) : IsProbabilityMeasure (tripleLaw n) := by
  have := row_probability ([] : List (Row n))
  constructor
  rw [tripleLaw,Measure.map_apply (realize_meas n) MeasurableSet.univ,preimage_univ,measure_univ]

theorem triple_integral {f : RowTriple n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂tripleLaw n) = three (fun u v w => f (u,v,w)) := by
  have := row_probability ([] : List (Row n))
  have hm : Measurable (fun x => f (realizeRows x)) := hf.comp (realize_meas _)
  unfold tripleLaw
  rw [lintegral_map hf (realize_meas _),lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro u
  have hh : Measurable (fun p : Row n × Row n => f (realizeRows (u,p))) :=
    hm.comp (measurable_prodMk_left (x := u))
  have hu : Measurable (fun p : Row n × Row n => f (u,p)) :=
    hf.comp (measurable_prodMk_left (x := u))
  rw [← joint_lintegral u hu,jointRows,lintegral_map hu (paired_measurable u),
    lintegral_prod _ hh.aemeasurable]
  have hv : Measurable (fun p : Row n × Row n => f (u,paired u p)) :=
    hu.comp (paired_measurable u)
  have := row_probability [u]
  rw [lintegral_prod _ hv.aemeasurable]
  have he : Measurable (fun v => ∫⁻ z, f (u,paired u (v,z)) ∂stdGaussian (Row n)) :=
    hv.lintegral_prod_right'
  exact (lintegral_map he (row_measurable [u])).symm

end Landau
