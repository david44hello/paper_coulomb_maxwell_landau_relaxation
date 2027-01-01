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

private lemma continuous_cross_pair :
    Continuous (fun p : V × V => cross p.1 p.2) := by
  let pack : (Fin 3 → ℝ) →ₗ[ℝ] V :=
    { toFun := fun v => WithLp.toLp 2 v
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hcoord (k : Fin 3) : Continuous (fun v : V => v.ofLp k) := by
    let L : V →ₗ[ℝ] ℝ :=
      { toFun := fun v => v.ofLp k
        map_add' := by intro x y; rfl
        map_smul' := by intro c x; rfl }
    exact L.continuous_of_finiteDimensional
  have hterm (a b : Fin 3) :
      Continuous (fun p : V × V => p.1.ofLp a * p.2.ofLp b) :=
    ((hcoord a).comp continuous_fst).mul ((hcoord b).comp continuous_snd)
  have hc : Continuous (fun p : V × V => p.1.ofLp ⨯₃ p.2.ofLp) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact (hterm 1 2).sub (hterm 2 1)
    · exact (hterm 2 0).sub (hterm 0 2)
    · exact (hterm 0 1).sub (hterm 1 0)
  exact pack.continuous_of_finiteDimensional.comp hc

theorem transport_borel {n : ℕ} {f : V → ℝ} {g : V → V}
    (hf : Measurable f) (hg : Measurable g) (i j : Idx n) :
    Measurable (transportFlux f g i j) := by
  have he (k : Idx n) : Measurable (fun x : Gas n => x k) :=
    measurable_pi_apply k
  have hp (s : Finset (Idx n)) :
      Measurable (fun x : Gas n => ∏ k ∈ s, √(f (x k))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact measurable_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (Real.continuous_sqrt.measurable.comp (hf.comp (he a))).mul ih
  have hgrad (k : Idx n) :
      Measurable (fun x : Gas n => gradProduct f g x k) := by
    exact (hp (Finset.univ.erase k)).smul (hg.comp (he k))
  exact continuous_cross_pair.measurable.comp
    (((he i).sub (he j)).prodMk ((hgrad i).sub (hgrad j)))

end Landau
