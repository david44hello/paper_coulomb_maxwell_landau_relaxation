-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FrameBasics

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem rr_inner_ones {n : ℕ} (x : Row n) :
    inner ℝ (WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) x = ∑ i, x i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply]

private theorem rr_ones_fixed {n : ℕ} (U : Row n ≃ₗᵢ[ℝ] Row n)
    (hU : ∀ z, (∑ i, U z i) = ∑ i, z i) :
    U (WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) =
      (WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) := by
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨z, rfl⟩ := U.surjective y
  rw [LinearIsometryEquiv.inner_map_map]
  exact (rr_inner_ones z).trans ((hU z).symm.trans (rr_inner_ones (U z)).symm)

private theorem rr_centerRow_eq {n : ℕ} (x : Row n) :
    centerRow x = x - ((∑ j, x j) / Count n) •
      (WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) := by
  ext i
  first
    | (change x i - (∑ j, x j) / Count n = x i - ((∑ j, x j) / Count n) * 1
       rw [mul_one])
    | simp [centerRow]

private theorem rr_centerRow_comm {n : ℕ} (U : Row n ≃ₗᵢ[ℝ] Row n)
    (hU : ∀ z, (∑ i, U z i) = ∑ i, z i) (x : Row n) :
    centerRow (U x) = U (centerRow x) := by
  rw [rr_centerRow_eq (U x), rr_centerRow_eq x, LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.map_smul, rr_ones_fixed U hU, hU x]

private theorem rr_sum_comm {n : ℕ} (L : List (Row n)) (U : Row n ≃ₗᵢ[ℝ] Row n)
    (c : Row n) :
    ((L.map U).map fun a => inner ℝ a (U c) • a).sum =
      U ((L.map fun a => inner ℝ a c • a).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul,
      LinearIsometryEquiv.inner_map_map]

private theorem rr_remaining_comm {n : ℕ} (L : List (Row n)) (U : Row n ≃ₗᵢ[ℝ] Row n)
    (hU : ∀ z, (∑ i, U z i) = ∑ i, z i) (x : Row n) :
    remaining (L.map U) (U x) = U (remaining L x) := by
  unfold remaining
  rw [rr_centerRow_comm U hU x, rr_sum_comm L U (centerRow x),
    LinearIsometryEquiv.map_sub]

private theorem rr_direction_comm {n : ℕ} (L : List (Row n)) (U : Row n ≃ₗᵢ[ℝ] Row n)
    (hU : ∀ z, (∑ i, U z i) = ∑ i, z i) (x : Row n) :
    direction (L.map U) (U x) = U (direction L x) := by
  unfold direction
  rw [rr_remaining_comm L U hU x, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.map_smul]

theorem rowLaw_isometry {n : ℕ} (L : List (Row n)) (U : Row n ≃ₗᵢ[ℝ] Row n)
    (hU : ∀ z, (∑ i, U z i) = ∑ i, z i) :
    MeasurePreserving U (rowLaw L) (rowLaw (L.map U)) := by
  have hm : Measurable (U : Row n → Row n) := U.continuous.measurable
  have hg : (ProbabilityTheory.stdGaussian (Row n)).map (U : Row n → Row n) =
      ProbabilityTheory.stdGaussian (Row n) :=
    ProbabilityTheory.stdGaussian_map U
  have hc : (U : Row n → Row n) ∘ direction L = direction (L.map U) ∘ U :=
    funext fun x => (rr_direction_comm L U hU x).symm
  refine ⟨hm, ?_⟩
  unfold rowLaw
  rw [Measure.map_map hm (row_measurable L), hc,
    ← Measure.map_map (row_measurable (L.map U)) hm, hg]

end Landau
