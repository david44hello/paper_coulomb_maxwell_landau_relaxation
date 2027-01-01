-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowSmooth
public import Landau.Align

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem moved_frame {n : ℕ} {u v w y : Row n}
    (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u]) (hw : w ∈ rowSphere [u,v])
    (hy : y ∈ rowSphere []) :
    align u y v ∈ rowSphere [y] ∧ align u y w ∈ rowSphere [y,align u y v] := by
  let U := align u y
  have he : U u = y := align_self hu.1 hy.1
  have hfix (z : Row n) (hz : inner ℝ u z = 0) : inner ℝ y (U z) = 0 := by
    rw [← he,U.inner_map_map,hz]
  have hc := align_center hu.2.1 hy.2.1
  have h1 : inner ℝ y (U v) = 0 := hfix _ (hv.2.2 _ (by simp))
  have h2 : inner ℝ y (U w) = 0 := hfix _ (hw.2.2 _ (by simp))
  have h3 : inner ℝ (U v) (U w) = 0 := (U.inner_map_map v w).trans (hw.2.2 _ (by simp))
  refine ⟨⟨(U.norm_map _).trans hv.1,(hc v).trans hv.2.1,?_⟩,
    ⟨(U.norm_map _).trans hw.1,(hc w).trans hw.2.1,?_⟩⟩
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact h1
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact h2
    · exact h3

end Landau
