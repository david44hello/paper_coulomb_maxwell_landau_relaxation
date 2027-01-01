-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Evaluation at a fixed row is continuous in the operator. -/
private lemma label_eval_continuous {n : ℕ} (z : Row n) :
    Continuous (fun U : ParticleOp n => U z) := by
  first
    | exact continuous_eval_const z
    | exact (ContinuousLinearMap.apply ℝ (Row n) z).continuous
    | fun_prop

/-- Every coordinate of the evaluation is continuous in the operator. -/
private lemma label_coord_continuous {n : ℕ} (z : Row n) (i : Idx n) :
    Continuous (fun U : ParticleOp n => U z i) := by
  have hz := label_eval_continuous z
  first
    | exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hz
    | exact (PiLp.continuous_apply 2 (fun _ : Idx n => ℝ) i).comp hz
    | fun_prop

private lemma label_norm_closed {n : ℕ} (z : Row n) :
    IsClosed {U : ParticleOp n | ‖U z‖ = ‖z‖} :=
  isClosed_eq (label_eval_continuous z).norm continuous_const

private lemma label_sum_closed {n : ℕ} (z : Row n) :
    IsClosed {U : ParticleOp n | (∑ i, U z i) = ∑ i, z i} :=
  isClosed_eq (continuous_finsetSum Finset.univ fun i _ => label_coord_continuous z i)
    continuous_const

private lemma label_set_eq (n : ℕ) :
    {U : ParticleOp n | labelOrthogonal U} =
      (⋂ z : Row n, {U : ParticleOp n | ‖U z‖ = ‖z‖}) ∩
        ⋂ z : Row n, {U : ParticleOp n | (∑ i, U z i) = ∑ i, z i} := by
  apply Set.ext
  intro U
  constructor
  · intro hU
    have h : labelOrthogonal U := hU
    obtain ⟨h1, h2⟩ := h
    exact Set.mem_inter (Set.mem_iInter.2 fun z => h1 z) (Set.mem_iInter.2 fun z => h2 z)
  · intro hU
    obtain ⟨h1, h2⟩ := (Set.mem_inter_iff _ _ _).1 hU
    have h : labelOrthogonal U :=
      ⟨fun z => Set.mem_iInter.1 h1 z, fun z => Set.mem_iInter.1 h2 z⟩
    exact h

private lemma label_norm_le {n : ℕ} {U : ParticleOp n} (h : labelOrthogonal U) :
    ‖U‖ ≤ 1 := by
  obtain ⟨h1, _⟩ := h
  refine ContinuousLinearMap.opNorm_le_bound U zero_le_one fun z => ?_
  rw [one_mul]
  exact (h1 z).le

theorem isClosed_label (n : ℕ) :
    IsCompact {U : ParticleOp n | labelOrthogonal U} := by
  have hfin : FiniteDimensional ℝ (ParticleOp n) := inferInstance
  have hproper : ProperSpace (ParticleOp n) := FiniteDimensional.proper ℝ (ParticleOp n)
  have hclosed : IsClosed {U : ParticleOp n | labelOrthogonal U} := by
    rw [label_set_eq]
    exact (isClosed_iInter fun z => label_norm_closed z).inter
      (isClosed_iInter fun z => label_sum_closed z)
  refine (isCompact_closedBall (0 : ParticleOp n) 1).of_isClosed_subset hclosed ?_
  intro U hU
  have h : labelOrthogonal U := hU
  exact mem_closedBall_zero_iff.2 (label_norm_le h)

end Landau
