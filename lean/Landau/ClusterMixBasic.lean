-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.PermutationGraph

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private theorem mix_permute_smooth (hu : ContDiff ℝ ∞ u)
    (e : Equiv.Perm (Idx n)) :
    ContDiff ℝ ∞ (fun x : Gas n => u (x ∘ e)) := by
  let L : Gas n →ₗ[ℝ] Gas n :=
    { toFun := fun x => x ∘ e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact hu.comp L.toContinuousLinearMap.contDiff

private theorem mix_sum_smooth (hu : ContDiff ℝ ∞ u)
    (s : Finset (Equiv.Perm (Idx n))) :
    ContDiff ℝ ∞ (fun x : Gas n => ∑ e ∈ s, (u (x ∘ e)) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | @insert e s he ih =>
    simp only [Finset.sum_insert he]
    have ht := mix_permute_smooth hu e
    have ht2 : ContDiff ℝ ∞ (fun x : Gas n => (u (x ∘ e)) ^ 2) := by
      simp only [sq]
      exact ht.mul ht
    exact ht2.add ih

private theorem mix_average_nonneg (u : Field n) (x : Gas n) :
    0 ≤ average u x := by
  unfold average
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem mix_average_permute (u : Field n) (e : Equiv.Perm (Idx n))
    (x : Gas n) :
    average u (x ∘ e) = average u x := by
  have hsum :
      (∑ σ : Equiv.Perm (Idx n), (u ((x ∘ e) ∘ σ)) ^ 2) =
        ∑ σ : Equiv.Perm (Idx n), (u (x ∘ σ)) ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft e)
      (fun σ : Equiv.Perm (Idx n) => (u (x ∘ σ)) ^ 2)
  unfold average
  rw [hsum]

theorem mix_regular (hu : ContDiff ℝ ∞ u) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ContDiff ℝ ∞ (mix u p) ∧ (∀ x, 0 < mix u p x) ∧
    Symmetric (πN n) (mix u p) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mix average
    simp only [div_eq_mul_inv]
    exact contDiff_const.add
      (contDiff_const.mul ((mix_sum_smooth hu Finset.univ).mul contDiff_const))
  · intro x
    unfold mix
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hp')
      (mul_nonneg hp.le (mix_average_nonneg u x))
  · intro e
    refine Filter.Eventually.of_forall fun x => ?_
    unfold mix
    rw [mix_average_permute u e x]

end Cluster

end Landau
