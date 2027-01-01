-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.FlatMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

open scoped RealInnerProductSpace

set_option maxHeartbeats 4000000

private theorem flat_inner_self (x : Gas n) :
    ⟪(WithLp.toLp 2 x : Flat n), (WithLp.toLp 2 x : Flat n)⟫ = energy x := by
  change (∑ i, ⟪x i, x i⟫) = ∑ i, ‖x i‖ ^ 2
  simp only [real_inner_self_eq_norm_sq]

private theorem continuousSMul_of_normedSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := by
  infer_instance

private theorem flat_continuousSMul (m : ℕ) :
    ContinuousSMul ℝ (Flat m) :=
  continuousSMul_of_normedSpace (Flat m)

attribute [local instance 2000] flat_continuousSMul

private def reflectAlong (d : Flat n) : Op n :=
  ContinuousLinearMap.id ℝ (Flat n) -
    (innerSL ℝ d).smulRight ((2 / ⟪d, d⟫) • d)

private theorem reflectAlong_apply (d z : Flat n) :
    reflectAlong d z = z - (⟪d, z⟫ * (2 / ⟪d, d⟫)) • d := by
  rw [← smul_smul]
  rfl

private theorem reflection_norm_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d z : E) (hd : ⟪d, d⟫ ≠ 0) :
    ‖z - (⟪d, z⟫ * (2 / ⟪d, d⟫)) • d‖ = ‖z‖ := by
  have he : ‖z - (⟪d, z⟫ * (2 / ⟪d, d⟫)) • d‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm z d]
    field_simp [hd] <;> ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private theorem reflectAlong_norm (d z : Flat n) (hd : ⟪d, d⟫ ≠ 0) :
    ‖reflectAlong d z‖ = ‖z‖ := by
  rw [reflectAlong_apply]
  exact reflection_norm_aux d z hd

private theorem reflectAlong_sum (d z : Flat n) (hd : (∑ i, d i) = 0) :
    (∑ i, reflectAlong d z i) = ∑ i, z i := by
  rw [reflectAlong_apply]
  change (∑ i, (z i - (⟪d, z⟫ * (2 / ⟪d, d⟫)) • d i)) = ∑ i, z i
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hd, smul_zero, sub_zero]

private theorem reflectAlong_sub (a b : Flat n)
    (he : ⟪a, a⟫ = ⟪b, b⟫) (hd : ⟪a - b, a - b⟫ ≠ 0) :
    reflectAlong (a - b) a = b := by
  have htwo : ⟪a - b, a⟫ * 2 = ⟪a - b, a - b⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm a b, he]
    ring
  have hone : ⟪a - b, a⟫ * (2 / ⟪a - b, a - b⟫) = 1 := by
    rw [← mul_div_assoc, htwo, div_self hd]
  rw [reflectAlong_apply, hone, one_smul, sub_sub_cancel]

theorem transitive {x y : Gas n} (hx : x ∈ shell n) (hy : y ∈ shell n) :
    ∃ U : Op n, Orth U ∧ move U x = y := by
  change energy x = 3 * Count n ∧ (∑ i, x i) = 0 at hx
  change energy y = 3 * Count n ∧ (∑ i, y i) = 0 at hy
  let a : Flat n := WithLp.toLp 2 x
  let b : Flat n := WithLp.toLp 2 y
  by_cases hab : a = b
  · refine ⟨ContinuousLinearMap.id ℝ (Flat n), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    exact congrArg (fun w : Flat n => WithLp.ofLp w) hab
  have hd : ⟪a - b, a - b⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  have he : ⟪a, a⟫ = ⟪b, b⟫ := by
    exact (flat_inner_self x).trans
      ((hx.1.trans hy.1.symm).trans (flat_inner_self y).symm)
  have hs : (∑ i, (a - b) i) = 0 := by
    change (∑ i, (x i - y i)) = 0
    rw [Finset.sum_sub_distrib, hx.2, hy.2, sub_zero]
  refine ⟨reflectAlong (a - b), ⟨?_, ?_⟩, ?_⟩
  · intro z
    exact reflectAlong_norm (a - b) z hd
  · intro z
    exact reflectAlong_sum (a - b) z hs
  · exact congrArg (fun w : Flat n => WithLp.ofLp w)
      (reflectAlong_sub a b he hd)

end Isotropic

end Landau
