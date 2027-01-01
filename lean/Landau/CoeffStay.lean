-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.TurnLinear

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma turn_relative {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (k : Fin 3) (t : ℝ) (x : Gas n) :
    turn i j k t x i - turn i j k t x j =
      spin k (2 * t) (x i - x j) := by
  simp only [turn, pushPair, Pi.add_apply, Pi.sub_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    sub_zero, zero_sub]
  module

private lemma softCoeff_turn {n : ℕ} (γ ε : ℝ) (i j : Idx n)
    (k : Fin 3) (t : ℝ) (x : Gas n) :
    softCoeff γ ε i j (turn i j k t x) = softCoeff γ ε i j x := by
  by_cases hij : i = j
  · subst j
    simp [softCoeff]
  · simp only [softCoeff, turn_relative i j hij k t x, spin_norm]

private lemma along_zero_of_turn_constant {n : ℕ} (f : Field n)
    (i j : Idx n) (k : Fin 3) (x : Gas n)
    (hc : ∀ t : ℝ, f (turn i j k t x) = f x) :
    along (pairDirection i j k) f x = 0 := by
  unfold along
  by_cases hd : DifferentiableAt ℝ f x
  · have hf : HasFDerivAt f (fderiv ℝ f x) (turn i j k 0 x) := by
      rw [turn_zero]
      exact hd.hasFDerivAt
    have hcurve : HasDerivAt (f ∘ (fun t : ℝ => turn i j k t x))
        (fderiv ℝ f x (pairDirection i j k x)) 0 :=
      hf.comp_hasDerivAt (0 : ℝ) (turn_speed i j k x)
    have heq : f ∘ (fun t : ℝ => turn i j k t x) =
        (fun _ : ℝ => f x) := by
      funext t
      exact hc t
    rw [heq] at hcurve
    exact hcurve.unique (hasDerivAt_const (0 : ℝ) (f x))
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

theorem coeff_stay {n : ℕ} (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (i j : Idx n) (k : Fin 3) (x : Gas n) :
    along (pairDirection i j k) (softCoeff γ ε i j) x = 0 := by
  apply along_zero_of_turn_constant
  intro t
  exact softCoeff_turn γ ε i j k t x

end Landau
