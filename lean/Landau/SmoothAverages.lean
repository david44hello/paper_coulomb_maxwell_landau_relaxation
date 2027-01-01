-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LocalAverage
public import Landau.RowPush

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem smooth_averages (h : RowEquivariance) : SmoothAverages := by
  intro n _ C f hf
  have hf' := hf.comp (assembly_diff (n := n) C)
  constructor
  · refine ⟨rowMeanOne_measurable C hf.continuous,?_⟩
    intro x hx
    have := joint_probability x
    have hμ : ∀ᵐ p ∂jointRows x, ‖p‖ ≤ 1 := by
      simpa [Metric.mem_closedBall] using joint_bounded x
    refine smooth_chart_integral hμ hx
      (fun y p => f (assemble C y (align x y p.1) (align x y p.2))) ?_
      (fun _ hy => mean_one_chart h C hf.continuous hx hy)
    let S := chartRow x ×ˢ (univ : Set (Row n × Row n))
    have h1 : ContDiffOn ℝ ∞ (fun p : Row n × Row n × Row n => align x p.1 p.2.1) S :=
      (align_smooth x).comp (f := fun p : Row n × Row n × Row n => (p.1,p.2.1)) (s := S)
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        (fun _ hp => ⟨hp.1,mem_univ _⟩)
    have h2 : ContDiffOn ℝ ∞ (fun p : Row n × Row n × Row n => align x p.1 p.2.2) S :=
      (align_smooth x).comp (f := fun p : Row n × Row n × Row n => (p.1,p.2.2)) (s := S)
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun _ hp => ⟨hp.1,mem_univ _⟩)
    have hvec : ContDiffOn ℝ ∞
        (fun p : Row n × Row n × Row n => (p.1,align x p.1 p.2.1,align x p.1 p.2.2)) S :=
      contDiff_fst.contDiffOn.prodMk (h1.prodMk h2)
    have result := hf'.comp_contDiffOn hvec
    exact result
  · intro u _
    refine ⟨?_,?_⟩
    · have hme := (rowMean_measurable C hf.continuous).comp
        ((measurable_const (a := u)).prodMk (measurable_id (α := Row n)))
      exact hme
    intro x hx
    have := row_probability [u,x]
    refine smooth_chart_integral (row_bounded [u,x]) hx
      (fun y w => f (assemble C u y (align x y w))) ?_
      (fun _ hy => mean_two_chart h C f hx hy)
    have hvec : ContDiffOn ℝ ∞
        (fun p : Row n × Row n => (u,p.1,align x p.1 p.2)) (chartRow x ×ˢ univ) :=
      contDiff_const.contDiffOn.prodMk (contDiff_fst.contDiffOn.prodMk (align_smooth x))
    have result := hf'.comp_contDiffOn hvec
    exact result

end Landau
