-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Align

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The sum of the entries is the inner product with a fixed vector. -/
private theorem match_row_ones (n : ℕ) :
    ∃ e : Row n, ∀ z : Row n, inner ℝ e z = ∑ i, z i := by
  refine ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), fun z => ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The reflection exchanging u and v fixes every vector with equal inner products. -/
private theorem match_row_fix {n : ℕ} (u v z : Row n)
    (hz : inner ℝ u z = inner ℝ v z) :
    (Submodule.span ℝ {u - v})ᗮ.reflection z = z := by
  rw [Submodule.reflection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hz, sub_self]

theorem match_row {n : ℕ} (u v : Row n)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0) (h : ‖u‖ = ‖v‖) :
    ∃ U : Row n ≃ₗᵢ[ℝ] Row n, (∀ z, (∑ i, U z i) = ∑ i, z i) ∧ U u = v ∧
      ∀ z, inner ℝ u z = inner ℝ v z → U z = z := by
  obtain ⟨e, he⟩ := match_row_ones n
  have hue : inner ℝ u e = (0 : ℝ) := by
    rw [real_inner_comm e u, he, hu]
  have hve : inner ℝ v e = (0 : ℝ) := by
    rw [real_inner_comm e v, he, hv]
  have hfix : (Submodule.span ℝ {u - v})ᗮ.reflection e = e :=
    match_row_fix u v e (hue.trans hve.symm)
  refine ⟨(Submodule.span ℝ {u - v})ᗮ.reflection, fun z => ?_,
    Submodule.reflection_sub h, fun z hz => match_row_fix u v z hz⟩
  have hmap := LinearIsometryEquiv.inner_map_map
    ((Submodule.span ℝ {u - v})ᗮ.reflection) e z
  rw [hfix, he, he] at hmap
  exact hmap

end Landau
