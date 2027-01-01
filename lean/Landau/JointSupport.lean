-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LinePenalty

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem joint_admissible (hn : 4 ≤ n) {u : Row n} (hu : u ∈ rowSphere []) :
    ∀ᵐ p ∂jointRows u, p.1 ∈ rowSphere [u] ∧ p.2 ∈ rowSphere [u,p.1] := by
  let S := {p : Row n × Row n | p.1 ∈ rowSphere [u] ∧ p.2 ∈ rowSphere [u] ∧
    inner ℝ p.1 p.2 = 0}
  have hm : MeasurableSet S := by
    have h1 : MeasurableSet {p : Row n × Row n | p.1 ∈ rowSphere [u]} :=
      measurable_fst (rowSphere_closed _).measurableSet
    have h2 : MeasurableSet {p : Row n × Row n | p.2 ∈ rowSphere [u]} :=
      measurable_snd (rowSphere_closed _).measurableSet
    exact h1.inter (h2.inter
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).measurableSet)
  have h : ∀ᵐ p ∂jointRows u, p ∈ S := by
    apply (ae_map_iff (paired_measurable u).aemeasurable hm).mpr
    apply (Measure.ae_prod_iff_ae_ae (paired_measurable u hm)).mpr
    filter_upwards [supported_rows _ hn _ (.single hu)] with v hv
    have hj := (ae_map_iff (row_measurable [u,v]).aemeasurable
      (rowSphere_closed [u,v]).measurableSet).mp (supported_rows _ hn _ (.pair hu hv))
    filter_upwards [hj] with z hz
    refine ⟨hv,⟨hz.1,hz.2.1,?_⟩,hz.2.2 v (by simp)⟩
    intro y hy
    exact hz.2.2 y (by simp_all)
  filter_upwards [h] with p hp
  refine ⟨hp.1,hp.2.1.1,hp.2.1.2.1,?_⟩
  intro y hy
  simp at hy
  rcases hy with rfl | rfl
  · exact hp.2.1.2.2 _ (by simp)
  · exact hp.2.2

end Landau
