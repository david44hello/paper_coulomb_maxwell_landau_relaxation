-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowJensen

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def particleAtom (m : ℝ) (x : ℝ) := ENNReal.ofReal (eta x / m)

theorem atom_meas (m : ℝ) : Measurable (particleAtom m) := by
  unfold particleAtom eta
  fun_prop

theorem row_bakry (be : RowBakryEmery) (hn : 4 ≤ n) {L : List (Row n)}
    (hl : FrameList L) {g : Row n → ℝ} (hg : RowSmooth L g) (hpos : ∀ x, 0 < g x) :
    (∫⁻ x, particleAtom (Count n) (g x) ∂rowLaw L) ≤
      particleAtom (Count n) (∫ x, g x ∂rowLaw L) +
      ENNReal.ofReal (2/((n:ℝ)-L.length-1)/Count n) *
      ∫⁻ x, rowSlope L x (fun y => √(g y)) ∂rowLaw L := by
  have hm := count_pos n
  have hscale (x : ℝ) :
      particleAtom (Count n) x = ENNReal.ofReal (1/Count n) * ENNReal.ofReal (eta x) := by
    unfold particleAtom
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (be n hn _ hl g hg hpos) _).trans ?_
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have he : 1 / Count n * (2 / ((n:ℝ)-L.length-1)) = 2 / ((n:ℝ)-L.length-1) / Count n := by ring
  rw [← ENNReal.ofReal_mul (by positivity),he]

end Landau
