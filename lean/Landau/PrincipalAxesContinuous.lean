-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

private theorem continuous_gram {f : Gas n → V} (hf : Continuous f) :
    Continuous (fun x : Gas n => gram x (f x)) := by
  unfold gram
  fun_prop

private theorem continuous_coord (i : Fin 3) :
    Continuous (fun z : V => z i) := by
  let p : V →ₗ[ℝ] ℝ :=
    { toFun := fun z => z i
      map_add' := by intro u v; rfl
      map_smul' := by intro c u; rfl }
  exact p.continuous_of_finiteDimensional

private theorem continuous_triple {u v w : Gas n → V}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => triple (u x) (v x) (w x)) := by
  have hu' (i : Fin 3) : Continuous (fun x => u x i) :=
    (continuous_coord i).comp hu
  have hv' (i : Fin 3) : Continuous (fun x => v x i) :=
    (continuous_coord i).comp hv
  have hw' (i : Fin 3) : Continuous (fun x => w x i) :=
    (continuous_coord i).comp hw
  have minor (i j : Fin 3) :
      Continuous (fun x => v x i * w x j - v x j * w x i) :=
    ((hv' i).mul (hw' j)).sub ((hv' j).mul (hw' i))
  unfold triple
  exact (((hu' 0).mul (minor 1 2)).add ((hu' 1).mul (minor 2 0))).add
    ((hu' 2).mul (minor 0 1))

theorem measurable_witness (n : ℕ) :
    Measurable (fun x : Gas n => witness (center x)) := by
  have hc : Continuous (center (n := n)) := by
    unfold center
    fun_prop
  have hu : Continuous (fun x : Gas n => gram x probe) :=
    continuous_gram continuous_const
  have hv := continuous_gram hu
  have hw := continuous_gram hv
  have h : Continuous (witness (n := n)) := by
    unfold witness
    exact continuous_triple hu hv hw
  exact (h.comp hc).measurable

end PrincipalAxes

end Landau
