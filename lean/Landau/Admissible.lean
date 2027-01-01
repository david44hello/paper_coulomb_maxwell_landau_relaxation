-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GramSchmidt
public import Landau.RowSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory
variable {n : ℕ}

theorem rowSphere_closed (L : List (Row n)) : IsClosed (rowSphere L) := by
  have he : rowSphere L =
      {x : Row n | ‖x‖ = 1} ∩ {x : Row n | (∑ i, x i) = 0} ∩
      ⋂ y ∈ L, {x : Row n | inner ℝ y x = 0} := by
    ext x
    simp [rowSphere,and_assoc]
  rw [he]
  have hc : Continuous (fun x : Row n => ∑ i, x i) := by fun_prop
  exact ((isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq hc continuous_const)).inter
      (isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem direction_valid {L : List (Row n)} (h : FrameList L)
    {x : Row n} (hx : remaining L x ≠ 0) : direction L x ∈ rowSphere L := by
  have hnorm : ‖direction L x‖ = 1 := by
    rw [direction, norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨hnorm,?_⟩
  cases h with
  | nil =>
    have hs : (∑ i, direction [] x i) = 0 := by
      change (∑ i, ‖remaining [] x‖⁻¹ * remaining [] x i) = 0
      rw [← Finset.mul_sum]
      simp [remaining,centerRow_sum]
    exact ⟨hs,by simp⟩
  | @single u h =>
    have hr : remaining [u] x = centerRow x - inner ℝ u (centerRow x) • u := by
      simp [remaining]
    have hs : (∑ i, remaining [u] x i) = 0 := by
      rw [hr]
      change (∑ i, (centerRow x i - inner ℝ u (centerRow x) * u i)) = 0
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,centerRow_sum,h.2.1,mul_zero,sub_zero]
    constructor
    · change (∑ i, ‖remaining [u] x‖⁻¹ * remaining [u] x i) = 0
      rw [← Finset.mul_sum,hs,mul_zero]
    · simp only [List.mem_singleton, forall_eq]
      rw [direction,inner_smul_right,hr,inner_sub_right,inner_smul_right,
        real_inner_self_eq_norm_sq,h.1,one_pow,mul_one,sub_self,mul_zero]
  | @pair u v hu hv =>
    obtain ⟨hs,_,h1,h2⟩ := row_orthogonal hu.1 hv.1 (hv.2.2 _ (by simp)) hu.2.1 hv.2.1 hx
    exact ⟨hs,by simp [h1,h2]⟩

theorem frames_supported
    (hs : ∀ {n : ℕ} {L : List (Row n)}, L.length ≤ n →
      ∀ᵐ x ∂stdGaussian (Row n), remaining L x ≠ 0) :
    RowSupport := by
  intro n hn L h
  have hlen : L.length ≤ n := by cases h <;> simp <;> omega
  exact (ae_map_iff (row_measurable L).aemeasurable (rowSphere_closed L).measurableSet).mpr
    ((hs hlen).mono fun _ hx => direction_valid h hx)

end Landau
