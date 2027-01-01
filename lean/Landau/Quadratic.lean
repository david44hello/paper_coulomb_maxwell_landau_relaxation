-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Projection
public import Landau.QuadIdentity
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem project_bound {x : Gas n} (hs : x ∈ shell n) (w : Gas n) :
    reducedAt x (tangentPart x w) ≤ pairSq x w / Count n := by
  have h := quadratic_identity hs (project_tangent hs w)
  rw [project_rotation] at h
  rw [h]
  have hn := count_pos n
  have ht : 0 ≤ tensorSq x (tangentPart x w) := by unfold tensorSq; positivity
  exact le_trans (le_trans (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))

/-- Integrated consequences of the quadratic identity on smooth representatives. -/
theorem reduced_bound (f : Field n) :
    reduced f ≤ ENNReal.ofReal ((Count n - 1) / Count n) * smoothEnergy f ∧
    reduced f ≤ ENNReal.ofReal ((Count n - 1) / 4) * smoothD f := by
  have hn : 1 < Count n := by unfold Count; push_cast; linarith
  have hp : 0 < Count n := by linarith
  have hu : 0 < Count n - 1 := sub_pos.mpr hn
  have hi : reduced f ≤ ENNReal.ofReal (1 / Count n) *
      ∫⁻ x, ENNReal.ofReal (pairSq x (grad f x)) ∂πN n := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [gas_shell n] with x hx
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (project_bound hx (grad f x))
  have ha : reduced f ≤ ENNReal.ofReal ((Count n - 1) / Count n) * smoothEnergy f := by
    rw [smoothEnergy, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (Count n - 1) / Count n * (1 / (Count n - 1)) = 1 / Count n by field_simp]
    exact hi
  refine ⟨ha, ?_⟩
  rw [smoothD, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (Count n - 1) / 4 * (4 / Count n) = (Count n - 1) / Count n by ring]
  exact ha

end Landau
