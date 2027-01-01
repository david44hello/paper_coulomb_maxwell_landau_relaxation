-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private lemma slope_continuousAt (u v : Gas n)
    (hg : ContDiffAt ℝ 1 g x) :
    ContinuousAt (slope u v g) x := by
  unfold slope
  exact (hg.continuousAt_fderiv (by simp)).clm_apply
    (wedge u v).continuous.continuousAt

private lemma sum_continuousAt {α : Type} (s : Finset α)
    (F : α → Gas n → ℝ) (hF : ∀ i, ContinuousAt (F i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).add ih

private lemma angular_continuousOn (w : ι → Gas n)
    (hr : ∀ x ∈ shell n, ∀ u v : Gas n, ContDiffAt ℝ 1 (weighted u v q b) x) :
    ContinuousOn (angular w q b) (shell n) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold angular
  apply ContinuousAt.div_const
  apply sum_continuousAt
  intro i
  apply sum_continuousAt
  intro j
  exact slope_continuousAt (w i) (w j) (hr x hx (w i) (w j))

theorem angular_cont (w : ι → Gas n)
    (hr : ∀ x ∈ shell n, ∀ u v : Gas n, ContDiffAt ℝ 1 (weighted u v q b) x) :
    ∃ D : Field n, Continuous D ∧ ∀ x ∈ shell n, D x = angular w q b x := by
  have hc := angular_continuousOn w hr
  let f : C(shell n, ℝ) :=
    ⟨(shell n).restrict (angular w q b), continuousOn_iff_continuous_restrict.mp hc⟩
  have hs : IsClosed (shell n) := (shell_compact n).isClosed
  have he : IsClosedEmbedding (Subtype.val : shell n → Gas n) :=
    hs.isClosedEmbedding_subtypeVal
  first
  | obtain ⟨D, hD⟩ := f.exists_restrict_eq hs
  | obtain ⟨D, hD⟩ := f.exists_extension he
  | obtain ⟨D, hD⟩ := f.exists_extension hs
  refine ⟨D, D.continuous, ?_⟩
  intro x hx
  let y : shell n := ⟨x, hx⟩
  change D y = f y
  first
  | exact DFunLike.congr_fun hD y
  | exact congrFun hD y
  | exact hD y

end SphereCalculus

end Landau
