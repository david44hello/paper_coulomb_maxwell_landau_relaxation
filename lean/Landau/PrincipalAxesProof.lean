-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDistinct
public import Landau.PrincipalAxesAnalytic
public import Landau.PrincipalAxesSwap
public import Landau.PrincipalAxesZeroSet
public import Landau.PrincipalAxesShift
public import Landau.PrincipalAxesContinuous
public import Landau.PrincipalAxesDiagonal
public import Landau.NormalFull

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

theorem example_nonzero (hn : 2 ≤ n) :
    ∃ x : Gas n, witness (center x) ≠ 0 := by
  obtain ⟨x,hx,hg⟩ := example_gram hn
  have hc : center x = x := by funext i; simp [center,hx]
  refine ⟨x,?_⟩
  rw [hc]
  norm_num [witness, triple, hg, probe]

/-- A nonzero analytic determinant on every line ending at our fixed sample
has a null exceptional set. Fubini and one invertible affine substitution
transfer this fact to product volume and hence to the Gaussian sample. -/
theorem principal_axes : WishartSimple := by
  intro n hn
  obtain ⟨y,hy⟩ := example_nonzero hn
  have hline (x : Gas n) : ∀ᵐ t : ℝ ∂volume, witness (center (drawing x y t)) ≠ 0 :=
    analytic_line_null (witness_line x y) (by simpa [drawing] using hy)
  obtain ⟨t,ht,h⟩ := line_ae (measurable_witness n) y hline
  have he := line_shift (measurable_witness n) y ht h
  have ha : ∀ᵐ x : Gas n ∂volume, Nonempty (Axes (center x)) :=
    he.mono (fun x hx => axes_of_witness hx)
  exact (gaussian_shell_ac n).ae_le ha

end PrincipalAxes

end Landau
