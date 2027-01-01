-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WeakTests
public import Landau.WeakPair
public import Landau.FirstSkew
public import Landau.PairTangent
public import Landau.CoeffSmooth
public import Landau.CoeffCost
public import Landau.CoeffStay
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem rotation_eq : tripleD (pairDirection (n := n)) = rotation := by
  funext f i j x
  ext k
  exact rotation_speed i j k x f

theorem collision_data (n : ℕ) (γ : ℝ) {ε : ℝ} (he : 0 < ε) :
    SquareData (pairDirection (n := n)) (softCoeff γ ε) := by
  refine ⟨direction_smooth,fun i j k x _ => direction_tangent i j k x,?_,
    coeff_smooth γ he,coeff_stay γ he⟩
  intro u v hu hv i j k
  simp only [along,rotation_speed]
  exact angular_ibp n u v hu hv i j k

theorem collision_graph :
    closedD (pairDirection (n := n)) = InGraph := by
  funext f g
  unfold closedD InGraph
  rw [rotation_eq]

def pairFactor (n : ℕ) := 2 / (Count n * (Count n-1))

theorem pair_factor_pos (n : ℕ) : 0 < pairFactor n := by
  have h : 1 < Count n := by unfold Count; exact_mod_cast (show 1 < n+2 by omega)
  exact div_pos (by norm_num) (mul_pos (count_pos n) (sub_pos.mpr h))

theorem collision_form (γ : ℝ) {ε : ℝ} (he : 0 < ε) :
    squareForm pairDirection (softCoeff γ ε) (Count n/4) (pairFactor n) =
      regularForm (n := n) γ ε := by
  funext f
  unfold squareForm regularForm pairFactor
  rw [collision_graph]
  simp only [coeff_cost γ he]

theorem collision_core (γ δ : ℝ) {ε : ℝ} (he : 0 < ε) :
    squareCore pairDirection (softCoeff γ ε) (Count n/4) (pairFactor n) δ =
      ellipticCore (n := n) γ ε δ := by
  funext f
  unfold squareCore ellipticCore pairFactor
  rw [rotation_eq,coeff_cost γ he]
  rfl

end Landau
