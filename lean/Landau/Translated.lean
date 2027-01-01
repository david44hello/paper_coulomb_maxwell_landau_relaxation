-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.AffineShell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

def cold (u : V) (T : ℝ) (x : Gas n) : Gas n :=
  fun i => (√T)⁻¹ • (x i - u)

theorem inverse_cold (u : V) {T : ℝ} (hT : 0 < T) (x : Gas n) :
    affine u T (cold u T x) = x := by
  funext i
  simp [affine,cold,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hT).ne']

theorem hot_affine (u : V) (T : ℝ) :
    MeasurePreserving (affine u T) (πN n) (hotLaw n u T) := by
  exact ⟨by unfold affine; fun_prop,rfl⟩

theorem hot_cold (u : V) {T : ℝ} (hT : 0 < T) :
    MeasurePreserving (cold u T) (hotLaw n u T) (πN n) := by
  have hm : Measurable (cold (n := n) u T) := by unfold cold; fun_prop
  refine ⟨hm,?_⟩
  rw [hotLaw,Measure.map_map hm (hot_affine u T).measurable]
  have hid : (cold (n := n) u T) ∘ affine u T = id := funext (affine_inverse u hT)
  rw [hid,Measure.map_id]

end Landau
