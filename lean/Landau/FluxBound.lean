-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss
public import Landau.FluxMeas

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_cross_cont :
    Continuous (fun z : V × V => cross z.1 z.2) := by
  let pack : (Fin 3 → ℝ) →ₗ[ℝ] V :=
    { toFun := fun a => WithLp.toLp 2 a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let coord (k : Fin 3) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.ofLp k
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have ha (k : Fin 3) : Continuous (fun z : V × V => z.1.ofLp k) :=
    (coord k).continuous_of_finiteDimensional.comp continuous_fst
  have hb (k : Fin 3) : Continuous (fun z : V × V => z.2.ofLp k) :=
    (coord k).continuous_of_finiteDimensional.comp continuous_snd
  have h (k l : Fin 3) : Continuous (fun z : V × V =>
      z.1.ofLp k * z.2.ofLp l - z.1.ofLp l * z.2.ofLp k) :=
    ((ha k).mul (hb l)).sub ((ha l).mul (hb k))
  have hc : Continuous (fun z : V × V => z.1.ofLp ⨯₃ z.2.ofLp) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact h 1 2
    · exact h 2 0
    · exact h 0 1
  exact pack.continuous_of_finiteDimensional.comp hc

private lemma flux_pairWeight_meas (γ : ℝ) :
    Measurable (pairWeight γ) := by
  have hs : Measurable (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) := by
    fun_prop
  have hp : Measurable (fun t : ℝ≥0∞ => t ^ (γ / 2)) := by
    first
    | fun_prop
    | exact ENNReal.measurable_rpow (γ / 2)
    | exact ENNReal.measurable_rpow
    | exact ENNReal.measurable_rpow.comp
        (show Measurable (fun t : ℝ≥0∞ => (t, γ / 2)) by fun_prop)
  exact hp.comp hs

theorem pair_integrand_meas (γ : ℝ) {f : V → ℝ} {g : V → V}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : V × V => pairWeight γ (z.1-z.2) * ENNReal.ofReal
      (‖cross (z.1-z.2) (√(f z.2) • g z.1 - √(f z.1) • g z.2)‖^2)) := by
  have hd : Measurable (fun z : V × V => z.1 - z.2) := by
    fun_prop
  have hw : Measurable (fun z : V × V => pairWeight γ (z.1 - z.2)) :=
    (flux_pairWeight_meas γ).comp hd
  have hm : Measurable (fun z : V × V =>
      (z.1 - z.2, √(f z.2) • g z.1 - √(f z.1) • g z.2)) := by
    fun_prop
  have hc : Measurable (fun z : V × V =>
      cross (z.1 - z.2) (√(f z.2) • g z.1 - √(f z.1) • g z.2)) :=
    flux_cross_cont.measurable.comp hm
  have hs : Measurable (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) := by
    fun_prop
  exact hw.mul (hs.comp hc)

end Landau
