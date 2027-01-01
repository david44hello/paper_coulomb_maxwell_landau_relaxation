-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FrameBasics

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

/-- At most n+1 vectors in dimension n+2 have a common nonzero orthogonal vector. -/
private theorem rs_orth {n : ℕ} (M : List (Row n)) (hM : M.length ≤ n + 1) :
    ∃ v : Row n, v ≠ 0 ∧ ∀ a ∈ M, inner ℝ v a = 0 := by
  have hcard : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun i : Fin M.length => M.get i))) ≤ n + 1 := by
    have h1 : Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun i : Fin M.length => M.get i))) ≤
          Fintype.card (Fin M.length) :=
      finrank_range_le_card (R := ℝ) (fun i : Fin M.length => M.get i)
    rw [Fintype.card_fin] at h1
    exact h1.trans hM
  have hmem : ∀ a ∈ M,
      a ∈ Submodule.span ℝ (Set.range (fun i : Fin M.length => M.get i)) := by
    intro a ha
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    exact Submodule.subset_span ⟨i, hi⟩
  generalize Submodule.span ℝ (Set.range (fun i : Fin M.length => M.get i)) = S
    at hcard hmem
  have hS : S ≠ ⊤ := by
    intro ht
    have h2 : Module.finrank ℝ (⊤ : Submodule ℝ (Row n)) = n + 2 := by
      rw [finrank_top]
      exact finrank_euclideanSpace_fin
    rw [ht, h2] at hcard
    omega
  have hO : Submodule.orthogonal S ≠ ⊥ := fun hb =>
    hS (Submodule.orthogonal_eq_bot_iff.1 hb)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO
  exact ⟨v, hv0, fun a ha => (Submodule.mem_orthogonal' S v).1 hv a (hmem a ha)⟩

/-- A nonzero linear functional is almost surely nonzero for the standard Gaussian. -/
private theorem rs_ae {n : ℕ} (v : Row n) (hv : v ≠ 0) :
    ∀ᵐ x ∂stdGaussian (Row n), inner ℝ v x ≠ 0 := by
  have hm : Measurable (innerSL ℝ v) := (innerSL ℝ v).continuous.measurable
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (Row n)) (innerSL ℝ v)
  rw [variance_dual_stdGaussian] at hmap
  have hne : Real.toNNReal (‖innerSL ℝ v‖ ^ 2) ≠ 0 := by
    rw [innerSL_apply_norm]
    exact (Real.toNNReal_pos.2 (pow_pos (norm_pos_iff.2 hv) 2)).ne'
  have h0 : (stdGaussian (Row n)).map (innerSL ℝ v) {0} = 0 := by
    rw [hmap]
    exact (nullSingletonClass_gaussianReal hne).measure_singleton 0
  rw [Measure.map_apply hm (measurableSet_singleton 0)] at h0
  have he : {x : Row n | ¬ (inner ℝ v x ≠ 0)} = (innerSL ℝ v) ⁻¹' {0} := by
    ext x
    first
      | exact not_not
      | simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
          innerSL_apply_apply, ne_eq, not_not]
      | simp
  rw [ae_iff, he]
  exact h0

/-- Centering subtracts a multiple of the constant vector. -/
private theorem rs_center {n : ℕ} (x : Row n) :
    centerRow x = x - ((∑ j, x j) / Count n) •
      (WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) := by
  ext i
  first
    | (change x i - (∑ j, x j) / Count n = x i - (∑ j, x j) / Count n * 1
       rw [mul_one])
    | simp only [centerRow, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
    | simp [centerRow]

/-- A vector orthogonal to the whole list is orthogonal to its combinations. -/
private theorem rs_sum {n : ℕ} (v : Row n) (f : Row n → ℝ) (L : List (Row n))
    (hL : ∀ a ∈ L, inner ℝ v a = 0) :
    inner ℝ v (L.map fun a => f a • a).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : inner ℝ v a = 0 := hL a List.mem_cons_self
    have ht : inner ℝ v (L.map fun a => f a • a).sum = 0 :=
      ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    rw [inner_add_right, inner_smul_right, ha, ht, mul_zero, add_zero]

theorem remaining_nonzero {n : ℕ} {L : List (Row n)} (h : L.length ≤ n) :
    ∀ᵐ x ∂stdGaussian (Row n), remaining L x ≠ 0 := by
  obtain ⟨v, hv0, hv⟩ := rs_orth
    ((WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) :: L)
    (by rw [List.length_cons]; omega)
  have hone : inner ℝ v (WithLp.toLp 2 (fun _ : Idx n => (1 : ℝ)) : Row n) = 0 :=
    hv _ List.mem_cons_self
  have hL : ∀ a ∈ L, inner ℝ v a = 0 := fun a ha =>
    hv a (List.mem_cons_of_mem _ ha)
  filter_upwards [rs_ae v hv0] with x hx
  intro h0
  apply hx
  have hs : inner ℝ v (L.map fun a => inner ℝ a (centerRow x) • a).sum = 0 :=
    rs_sum v (fun a => inner ℝ a (centerRow x)) L hL
  have hc : inner ℝ v (centerRow x) = inner ℝ v x := by
    rw [rs_center, inner_sub_right, inner_smul_right, hone, mul_zero, sub_zero]
  have h1 : inner ℝ v (remaining L x) = 0 := by
    rw [h0, inner_zero_right]
  rw [remaining, inner_sub_right, hs, sub_zero, hc] at h1
  exact h1

end Landau
