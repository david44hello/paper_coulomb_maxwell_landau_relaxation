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

private lemma flux_cross_continuous :
    Continuous (fun p : V × V => cross p.1 p.2) := by
  let e : V ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have ha (k : Fin 3) : Continuous (fun p : V × V => p.1.ofLp k) :=
    (continuous_apply k).comp (e.continuous.comp continuous_fst)
  have hb (k : Fin 3) : Continuous (fun p : V × V => p.2.ofLp k) :=
    (continuous_apply k).comp (e.continuous.comp continuous_snd)
  have hc : Continuous (fun p : V × V => p.1.ofLp ⨯₃ p.2.ofLp) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
    · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
    · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))
  exact e.symm.continuous.comp hc

private lemma flux_grad_measurable {n : ℕ} {f : V → ℝ} {g : V → V}
    (hf : Measurable f) (hg : Measurable g) (i : Idx n) :
    Measurable (fun x : Gas n => gradProduct f g x i) := by
  have hx (j : Idx n) : Measurable (fun x : Gas n => x j) :=
    measurable_pi_apply j
  have hp (s : Finset (Idx n)) :
      Measurable (fun x : Gas n => ∏ j ∈ s, √(f (x j))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact measurable_const
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (Real.continuous_sqrt.measurable.comp (hf.comp (hx j))).mul ih
  exact (hp (Finset.univ.erase i)).smul (hg.comp (hx i))

private lemma flux_transport_measurable {n : ℕ} {f : V → ℝ} {g : V → V}
    (hf : Measurable f) (hg : Measurable g) (i j : Idx n) :
    Measurable (transportFlux f g i j) := by
  have hx (k : Idx n) : Measurable (fun x : Gas n => x k) :=
    measurable_pi_apply k
  have hd (k : Idx n) : Measurable (fun x : Gas n => gradProduct f g x k) :=
    flux_grad_measurable hf hg k
  exact flux_cross_continuous.measurable.comp
    (((hx i).sub (hx j)).prodMk ((hd i).sub (hd j)))

private lemma flux_sum_measurable {n : ℕ} (s : Finset (Idx n))
    (u : Gas n → Idx n → ℝ≥0∞)
    (hu : ∀ i, Measurable (fun x => u x i)) :
    Measurable (fun x => ∑ i ∈ s, u x i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

theorem cost_borel {n : ℕ} (γ : ℝ) {f : V → ℝ} {g : V → V}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (costDensity (n := n) γ f g) := by
  have hx (i : Idx n) : Measurable (fun x : Gas n => x i) :=
    measurable_pi_apply i
  have hsq : Measurable (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) := by
    fun_prop
  have hrpow : Measurable (fun t : ℝ≥0∞ => t ^ (γ / 2)) := by
    apply Continuous.measurable
    apply ENNReal.continuous_rpow_const
  have hw : Measurable (pairWeight γ) :=
    hrpow.comp hsq
  unfold costDensity
  refine measurable_const.mul ?_
  apply flux_sum_measurable
  intro i
  apply flux_sum_measurable
  intro j
  exact (hw.comp ((hx i).sub (hx j))).mul
    (hsq.comp (flux_transport_measurable hf hg i j))

end Landau
