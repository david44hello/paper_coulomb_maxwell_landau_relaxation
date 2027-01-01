-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationMeasure
public import Landau.FactorizationMass
public import Landau.FactorizationMeas
public import Landau.FactorizationBounds
public import Landau.FactorizationRatio
public import Landau.FactorizationUniform
public import Landau.FactorizationIndependent

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

open Peel

theorem collapse_window (hu : Window R b B u) (i : I) : Window R b B (collapse R i u) := by
  obtain ⟨hp,hm,_⟩ := cube_size (I := I) hu.positive
  refine ⟨hu.positive,hu.lower,((row_meas hu.meas i).div_const _).indicator hm,?_,?_⟩
  · intro x hx
    have h := (row_bounds hu i x).2 hx
    rw [collapse,Set.indicator_of_mem hx]
    exact ⟨(le_div_iff₀ hp).mpr h.1,(div_le_iff₀ hp).mpr h.2⟩
  · intro x hx
    exact Set.indicator_of_notMem hx _

private theorem eliminate (S : Finset I) (hu : Window R b B u) (hd : Depends R S u) :
    ∃ q : I → (I → V) → ℝ,
    (∀ i ∈ S, Valid R b B i (q i) ∧ ∀ x ∉ cube R, q i x = 0) ∧
    ∀ x ∈ cube R, u x * size R ^ Fintype.card I =
      (∫ y, u y) * size R ^ S.card * ∏ i ∈ S, q i x := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    refine ⟨fun _ _ => 0,by simp,?_⟩
    intro x hx
    obtain ⟨_,hm,_,hvol⟩ := cube_size (I := I) hu.positive
    have heq : u = (cube R).indicator (fun _ => u x) := by
      funext y
      by_cases hy : y ∈ cube R
      · rw [Set.indicator_of_mem hy]
        exact hd y hy x hx (by simp)
      · rw [Set.indicator_of_notMem hy,hu.vanish _ hy]
    have hmass : (∫ y, u y) = size R ^ Fintype.card I * u x :=
      (congrArg (fun g : (I → V) → ℝ => ∫ y, g y) heq).trans (by
        rw [integral_indicator hm,setIntegral_const,smul_eq_mul,hvol])
    rw [Finset.card_empty,pow_zero,mul_one,Finset.prod_empty,mul_one,hmass,mul_comm]
  | @insert i S hi ih =>
    have hs := (cube_size (I:=I) hu.positive).1
    have hc := collapse_window hu i
    have hmass := collapse_mass hu i hs (window_integrable hu) (window_integrable hc)
    obtain ⟨hv,heq⟩ := ratio_valid hu i hs (row_meas hu.meas i) (row_bounds hu i)
    obtain ⟨q,hq,hprod⟩ := ih hc (depends_collapse hd hu)
    refine ⟨Function.update q i (ratio i u),?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact ⟨hv,fun x hx => by rw [ratio,hu.vanish x hx,zero_div]⟩
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hq j hj
    · intro x hx
      have ht : (∏ j ∈ S, (Function.update q i (ratio i u)) j x) =
          ∏ j ∈ S, q j x := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      rw [Finset.prod_insert hi,ht,Function.update_self,Finset.card_insert_of_notMem hi,pow_succ]
      have hp := hprod x hx
      rw [hmass] at hp
      rw [heq x]
      linear_combination (size R * ratio i u x) * hp

theorem density_chain : ChainRule := by
  intro I _ _ R hR u hm _ hb ho
  obtain ⟨b,B,hb,hb'⟩ := hb
  have hu : Window R b B u := ⟨hR,hb,hm,hb',ho⟩
  have hd : Depends R Finset.univ u := fun x _ y _ he =>
    congrArg u (funext (fun i => he i (Finset.mem_univ _)))
  obtain ⟨q,hq,hprod⟩ := eliminate Finset.univ hu hd
  have hv (i : I) := (hq i (Finset.mem_univ _)).1
  refine ⟨q,fun i => (hv i).1,fun i => (hv i).2.1,
    ⟨_,fun i => (hv i).2.2.1⟩,fun i => (hv i).2.2.2,ae_of_all _ ?_⟩
  intro x
  by_cases hx : x ∈ cube R
  · have he := hprod x hx
    rw [Finset.card_univ,mul_right_comm (∫ y, u y)] at he
    exact mul_right_cancel₀ (pow_ne_zero _ (cube_size (I:=I) hR).1.ne') he
  · obtain ⟨i,_⟩ := not_forall.mp (show ¬ ∀ i, ‖x i‖ ≤ R from hx)
    rw [ho x hx,Finset.prod_eq_zero (Finset.mem_univ i) ((hq i (Finset.mem_univ _)).2 x hx),
      mul_zero]

end Factorization

end Landau
