-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ActProject

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- A label-orthogonal operator preserves the energy. -/
private theorem gaussian_act_energy {n : ℕ} {U : ParticleOp n} (hu : labelOrthogonal U)
    (x : Gas n) : energy (act U x) = energy x := by
  have h := act_pairing hu x x
  simp only [real_inner_self_eq_norm_sq] at h
  exact h

/-- The action is additive in the configuration. -/
private theorem gaussian_act_add {n : ℕ} (U : ParticleOp n) (x y : Gas n) :
    act U (x + y) = act U x + act U y := by
  have h := act_linear U x y 1
  simpa only [one_smul] using h

/-- The action commutes with removal of the mean. -/
private theorem gaussian_act_center {n : ℕ} {U : ParticleOp n} (hu : labelOrthogonal U)
    (x : Gas n) : center (act U x) = act U (center x) := by
  have hc : center x = x - (fun _ : Idx n => (Count n)⁻¹ • ∑ j, x j) := rfl
  rw [hc, act_sub, act_constant hu]
  funext i
  change act U x i - (Count n)⁻¹ • (∑ j, act U x j) =
    act U x i - (Count n)⁻¹ • (∑ j, x j)
  rw [act_center_sum hu]

/-- The action commutes with the normalized projection onto the shell. -/
private theorem gaussian_act_radial {n : ℕ} {U : ParticleOp n} (hu : labelOrthogonal U)
    (x : Gas n) : gasRadial (act U x) = act U (gasRadial x) := by
  have hr : ∀ y : Gas n,
      gasRadial y = (√(3 * Count n) / √(energy (center y))) • center y := fun _ => rfl
  rw [hr (act U x), hr x, act_smul, gaussian_act_center hu, gaussian_act_energy hu]

theorem act_invariant {n : ℕ} {U : ParticleOp n} (hu : labelOrthogonal U) :
    MeasurePreserving (act U) (πN n) (πN n) := by
  obtain ⟨I, hI⟩ := isometry_of_linear_energy (act U) (gaussian_act_add U)
    (fun a x => act_smul U x a) (gaussian_act_energy hu)
  exact invariant_map (act U) (gaussian_act_radial hu)
    (gas_gaussian_invariant (act U) I hI)

end Landau
