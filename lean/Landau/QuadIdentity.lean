-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Geometry
public import Landau.TangentSum
public import Landau.Frobenius

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma quad_coord_sum {n : ℕ} (x : Gas n) :
    (∑ i, (x i).ofLp) = (∑ i, x i).ofLp := by
  let f : V →+ (Fin 3 → ℝ) :=
    { toFun := fun u => u.ofLp
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (map_sum f x Finset.univ).symm

private lemma quad_coord_dot (u v : V) :
    u.ofLp ⬝ᵥ v.ofLp = inner ℝ u v := by
  change (∑ k : Fin 3, u k * v k) =
    ∑ k : Fin 3, inner ℝ (u k) (v k)
  apply Finset.sum_congr rfl
  intro k _
  first
  | rfl
  | exact mul_comm (u k) (v k)

private lemma quad_coord_sq (u : V) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [quad_coord_dot, real_inner_self_eq_norm_sq]

private lemma quad_cross_sq (u v : V) :
    (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ (u.ofLp ⨯₃ v.ofLp) =
      ‖cross u v‖ ^ 2 := by
  exact quad_coord_sq (cross u v)

private lemma quad_cross_sub_sq (u v s t : V) :
    ((u.ofLp - v.ofLp) ⨯₃ (s.ofLp - t.ofLp)) ⬝ᵥ
      ((u.ofLp - v.ofLp) ⨯₃ (s.ofLp - t.ofLp)) =
      ‖cross (u - v) (s - t)‖ ^ 2 := by
  exact quad_cross_sq (u - v) (s - t)

private lemma quad_cross_sum_sq {n : ℕ} (x w : Gas n) :
    (∑ i, (x i).ofLp ⨯₃ (w i).ofLp) ⬝ᵥ
      (∑ i, (x i).ofLp ⨯₃ (w i).ofLp) =
      ‖∑ i, cross (x i) (w i)‖ ^ 2 := by
  change (∑ i, (cross (x i) (w i)).ofLp) ⬝ᵥ
    (∑ i, (cross (x i) (w i)).ofLp) = _
  rw [quad_coord_sum (fun i => cross (x i) (w i)), quad_coord_sq]

private lemma quad_card (n : ℕ) :
    (Fintype.card (Idx n) : ℝ) = Count n := by
  simp only [Idx, Fintype.card_fin, Count]

private lemma quad_reduced {n : ℕ} (x w : Gas n) :
    (∑ j, (3 * (Fintype.card (Idx n) : ℝ) *
      ((w j).ofLp ⬝ᵥ (w j).ofLp) -
      ∑ i, ((x i).ofLp ⬝ᵥ (w j).ofLp) ^ 2)) =
      Count n * reducedAt x w := by
  have hc : Count n ≠ 0 := by
    unfold Count
    positivity
  unfold reducedAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [quad_card, quad_coord_sq]
  simp only [quad_coord_dot]
  field_simp [hc] <;> ring

theorem quadratic_identity {n : ℕ} {x w : Gas n} (hs : x ∈ shell n)
    (ht : Tangent x w) :
    pairSq x w / Count n = (∑ i, ‖cross (x i) (w i)‖^2) + reducedAt x w +
      ‖∑ i, cross (x i) (w i)‖^2 / Count n + tensorSq x w / Count n := by
  have hc : Count n ≠ 0 := by
    unfold Count
    positivity
  have hx : (∑ i, (x i).ofLp) = 0 := by
    rw [quad_coord_sum, hs.2] <;> rfl
  have hw : (∑ i, (w i).ofLp) = 0 := by
    rw [quad_coord_sum, ht.1] <;> rfl
  have horth : (∑ i, (x i).ofLp ⬝ᵥ (w i).ofLp) = 0 := by
    simp only [quad_coord_dot]
    exact ht.2
  have he : (∑ i, (x i).ofLp ⬝ᵥ (x i).ofLp) =
      3 * (Fintype.card (Idx n) : ℝ) := by
    simp only [quad_coord_sq, quad_card]
    exact hs.1
  have h := centered_cross_sum
    (fun i => (x i).ofLp) (fun i => (w i).ofLp) hx hw horth
  rw [centered_coercivity (fun i => (x i).ofLp)
        (fun i => (w i).ofLp) he,
      frobenius_sum (fun i => (x i).ofLp) (fun i => (w i).ofLp),
      quad_reduced x w, quad_cross_sum_sq x w, quad_card] at h
  simp only [quad_cross_sub_sq, quad_cross_sq] at h
  unfold pairSq tensorSq
  rw [h]
  field_simp [hc] <;> ring

end Landau
