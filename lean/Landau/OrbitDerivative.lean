-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BaseRows
public import Landau.ThreeSpheres

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

/-- On a fixed spectrum, the function is constant over all orthonormal triples. -/
def FrameConstant (C : Spectrum) (f : Field n) : Prop :=
  ∀ u v w : Row n, u ∈ rowSphere [] → v ∈ rowSphere [u] → w ∈ rowSphere [u,v] →
  ∀ u' v' w' : Row n, u' ∈ rowSphere [] → v' ∈ rowSphere [u'] → w' ∈ rowSphere [u',v'] →
    f (assemble C u v w) = f (assemble C u' v' w')

theorem row_trace (C : Spectrum) {u v w : Row n} (hu : u ∈ rowSphere [])
    (hv : v ∈ rowSphere [u]) (hw : w ∈ rowSphere [u,v]) (f : Field n) :
    let z := sphereGrad f (assemble C u v w)
    √C.first * inner ℝ u (frameGradient C z 0) +
      √C.second * inner ℝ v (frameGradient C z 1) +
      √C.third * inner ℝ w (frameGradient C z 2) = 0 := by
  let x := assemble C u v w
  let z := sphereGrad f x
  have hs : x ∈ shell n := assembled_shell C u v w hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1
  have ht : Tangent x z := project_tangent hs (grad f x)
  have hh : (∑ i, inner ℝ (z i) (assemble C u v w i)) = 0 := by
    rw [← ht.2]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [spatial_work] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.mpr (count_pos n)).ne'

def firstRemainder (u z : Row n) : Row n := z - inner ℝ u z • u

theorem remainder_props {u z : Row n} (hu : ‖u‖ = 1) (h1 : ∑ i, u i = 0) (h2 : ∑ i, z i = 0) :
    let a := firstRemainder u z
    (∑ i, a i) = 0 ∧ inner ℝ a u = 0 ∧ inner ℝ a z = ‖a‖^2 ∧
    ‖z‖^2 = inner ℝ u z ^ 2 + ‖a‖ ^ 2 := by
  intro a
  have ha : inner ℝ a u = 0 := by
    change inner ℝ (z - inner ℝ u z • u) u = 0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,
      one_pow,mul_one]
    exact sub_eq_zero.mpr (real_inner_comm _ _)
  have hr : a + inner ℝ u z • u = z := sub_add_cancel _ _
  have h3 : inner ℝ a z = ‖a‖ ^ 2 := by
    calc
      _ = inner ℝ a (a + inner ℝ u z • u) := by rw [hr]
      _ = _ := by rw [inner_add_right,inner_smul_right,ha,mul_zero,add_zero,real_inner_self_eq_norm_sq]
  refine ⟨?_,ha,h3,?_⟩
  · change (∑ i, (z i - inner ℝ u z * u i)) = 0
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,h1,h2,mul_zero,sub_zero]
  · calc
      _ = ‖a + inner ℝ u z • u‖^2 := by rw [hr]
      _ = _ := by
        rw [norm_add_sq_real,inner_smul_right,ha,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
        ring

end Landau
