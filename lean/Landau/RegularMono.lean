-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- The elliptic energy is monotone in the strength of the spherical diffusion. -/
private theorem ellipticCore_mono {n : ℕ} {γ ε a b : ℝ} (hab : a ≤ b) (f : Field n) :
    ellipticCore γ ε a f ≤ ellipticCore γ ε b f := by
  unfold ellipticCore
  exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hab) le_rfl)

/-- The constant sequence converges to its value in the L² metric. -/
private theorem tendsto_constant_sequence {n : ℕ} (f : Field n) :
    Tendsto (fun _ : ℕ => eLpNorm (f - f) 2 (πN n)) atTop (𝓝 0) := by
  have hzero : eLpNorm (f - f) 2 (πN n) = 0 := by
    rw [sub_self]
    exact eLpNorm_zero
  rw [hzero]
  exact tendsto_const_nhds

theorem relaxed_monotone {n : ℕ} {γ ε a b : ℝ} (h : a ≤ b)
    (f : Field n) :
    relaxedForm (ellipticCore γ ε a) f ≤ relaxedForm (ellipticCore γ ε b) f := by
  unfold relaxedForm
  exact iInf_mono fun u =>
    liminf_le_liminf (Eventually.of_forall fun k => ellipticCore_mono h (u.val k))

theorem relaxed_on_core {n : ℕ} (γ ε δ : ℝ) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    relaxedForm (ellipticCore γ ε δ) f ≤ ellipticCore γ ε δ f := by
  unfold relaxedForm
  exact iInf_le_of_le ⟨fun _ => f, fun _ => hf, tendsto_constant_sequence f⟩
    (le_of_eq (liminf_const (ellipticCore γ ε δ f)))

end Landau
