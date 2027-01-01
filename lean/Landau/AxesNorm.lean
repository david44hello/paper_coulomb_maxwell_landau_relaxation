-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleAxes

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma normalizedAxis_unit_center {n : ℕ} {x : Gas n}
    (hz : ∑ i, x i = 0) (e : V) (h : 0 < ‖spatialRow x e‖ ^ 2) :
    ‖normalizedAxis x e‖ = 1 ∧ (∑ i, normalizedAxis x e i) = 0 := by
  have hn : ‖spatialRow x e‖ ≠ 0 := by
    intro he
    rw [he] at h
    norm_num at h
  have hinv : 0 ≤ ‖spatialRow x e‖⁻¹ :=
    inv_nonneg.mpr (norm_nonneg _)
  constructor
  · unfold normalizedAxis
    rw [norm_smul, Real.norm_of_nonneg hinv, inv_mul_cancel₀ hn]
  · change (∑ i, ‖spatialRow x e‖⁻¹ * spatialRow x e i) = 0
    rw [← Finset.mul_sum, spatial_center hz e, mul_zero]

private lemma normalizedAxis_orthogonal {n : ℕ} {x : Gas n}
    (A : Axes x) (a b : Fin 3) (hab : a ≠ b) :
    inner ℝ (normalizedAxis x (A.e a)) (normalizedAxis x (A.e b)) = 0 := by
  unfold normalizedAxis
  rw [inner_smul_left, inner_smul_right, A.diag a b hab, mul_zero, mul_zero]

theorem axes_rows {n : ℕ} {x : Gas n} (A : Axes x) (hz : ∑ i, x i = 0) :
    normalizedAxis x (A.e 0) ∈ rowSphere [] ∧
    normalizedAxis x (A.e 1) ∈ rowSphere [normalizedAxis x (A.e 0)] ∧
    normalizedAxis x (A.e 2) ∈ rowSphere [normalizedAxis x (A.e 0),normalizedAxis x (A.e 1)] := by
  have h2 : 0 < ‖spatialRow x (A.e 2)‖ ^ 2 := A.full
  have h1 : 0 < ‖spatialRow x (A.e 1)‖ ^ 2 :=
    lt_trans h2 (A.desc (show (1 : Fin 3) < 2 by decide))
  have h0 : 0 < ‖spatialRow x (A.e 0)‖ ^ 2 :=
    lt_trans h1 (A.desc (show (0 : Fin 3) < 1 by decide))
  obtain ⟨hu, zu⟩ := normalizedAxis_unit_center hz (A.e 0) h0
  obtain ⟨hv, zv⟩ := normalizedAxis_unit_center hz (A.e 1) h1
  obtain ⟨hw, zw⟩ := normalizedAxis_unit_center hz (A.e 2) h2
  refine ⟨⟨hu, zu, ?_⟩, ⟨hv, zv, ?_⟩, ⟨hw, zw, ?_⟩⟩
  · intro y hy
    simp at hy
  · intro y hy
    simp only [List.mem_singleton] at hy
    subst y
    exact normalizedAxis_orthogonal A 0 1 (by decide)
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact normalizedAxis_orthogonal A 0 2 (by decide)
    · exact normalizedAxis_orthogonal A 1 2 (by decide)

end Landau
