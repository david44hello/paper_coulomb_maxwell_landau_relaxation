-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DiagRows
public import Landau.RowSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- The variational definition of collinearity agrees with the ordered spectral
coordinate for every frame, before any averaging. -/
theorem frame_collinearity (C : Spectrum)
    (hb : ∀ z : V, ‖z‖ ^ 2 = inner ℝ (C.e 0) z ^ 2 + inner ℝ (C.e 1) z ^ 2 +
      inner ℝ (C.e 2) z ^ 2)
    {u v w : Row n} (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u])
    (hw : w ∈ rowSphere [u,v]) :
    collinearity (assemble C u v w) = C.u := by
  let U := {z : V // ‖z‖ = 1}
  let z₀ : U := ⟨C.e 0,C.ortho.norm_eq_one 0⟩
  have : Nonempty U := ⟨z₀⟩
  let g := fun z : U => (∑ i, inner ℝ (assemble C u v w i) z.val ^ 2) / Count n
  have hs := frame_second C u v w hu.1 hv.1 hw.1
    (hv.2.2 u (by simp)) (hw.2.2 u (by simp)) (hw.2.2 v (by simp))
  have hmax (z : U) : g z ≤ C.first := by
    unfold g
    rw [hs]
    have hz := hb z.val
    rw [z.property,one_pow] at hz
    have h₂ := mul_le_mul_of_nonneg_right C.ordered.2.le (sq_nonneg (inner ℝ (C.e 1) z.val))
    have h₃ := mul_le_mul_of_nonneg_right (C.ordered.1.le.trans C.ordered.2.le)
      (sq_nonneg (inner ℝ (C.e 2) z.val))
    linarith only [h₂,h₃,congrArg (fun a => C.first * a) hz]
  have hz₀ : g z₀ = C.first := by
    unfold g z₀
    rw [hs]
    simp [orthonormal_iff_ite.mp C.ortho,C.ortho.norm_eq_one]
  have heq : (⨆ z : U, g z) = C.first := by
    refine le_antisymm (ciSup_le hmax) ?_
    have hbounded : BddAbove (range g) := ⟨C.first,by rintro _ ⟨z,rfl⟩; exact hmax z⟩
    exact hz₀.ge.trans (le_ciSup hbounded z₀)
  change 1 - (⨆ z : U, g z) / 3 = 1 - C.first/3
  rw [heq]

end Landau
