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

private lemma analytic_coord_sum {ι : Type} (s : Finset ι)
    (f : ℝ → ι → V) (k : Fin 3)
    (hf : ∀ i, AnalyticAt ℝ (fun t => f t i k) a) :
    AnalyticAt ℝ (fun t => (∑ i ∈ s, f t i) k) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma analytic_center_drawing (x y : Gas n) (a : ℝ)
    (i : Idx n) (k : Fin 3) :
    AnalyticAt ℝ (fun t => center (drawing x y t) i k) a := by
  have hc (c : ℝ) : AnalyticAt ℝ (fun _ : ℝ => c) a := by
    apply analyticAt_const
  have ht : AnalyticAt ℝ (fun t : ℝ => t) a := by
    apply analyticAt_id
  have hd (j : Idx n) :
      AnalyticAt ℝ (fun t => drawing x y t j k) a := by
    change AnalyticAt ℝ (fun t : ℝ => (1 - t) * x j k + t * y j k) a
    exact (((hc 1).sub ht).mul (hc (x j k))).add (ht.mul (hc (y j k)))
  have hs := analytic_coord_sum Finset.univ (drawing x y) k hd
  change AnalyticAt ℝ
    (fun t => drawing x y t i k - (Count n)⁻¹ * (∑ j, drawing x y t j) k) a
  exact (hd i).sub ((hc (Count n)⁻¹).mul hs)

private lemma analytic_inner_coords (u v : ℝ → V)
    (hu : ∀ k : Fin 3, AnalyticAt ℝ (fun t => u t k) a)
    (hv : ∀ k : Fin 3, AnalyticAt ℝ (fun t => v t k) a) :
    AnalyticAt ℝ (fun t => inner ℝ (u t) (v t)) a := by
  have h (k : Fin 3) :
      AnalyticAt ℝ (fun t => inner ℝ (u t k) (v t k)) a := by
    first
    | exact (hv k).mul (hu k)
    | exact (hu k).mul (hv k)
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private lemma analytic_gram_coord (X : ℝ → Gas n) (u : ℝ → V)
    (hX : ∀ (i : Idx n) (k : Fin 3), AnalyticAt ℝ (fun t => X t i k) a)
    (hu : ∀ k : Fin 3, AnalyticAt ℝ (fun t => u t k) a)
    (k : Fin 3) :
    AnalyticAt ℝ (fun t => gram (X t) (u t) k) a := by
  unfold gram
  refine analytic_coord_sum Finset.univ
    (fun t i => inner ℝ (u t) (X t i) • X t i) k ?_
  intro i
  change AnalyticAt ℝ (fun t => inner ℝ (u t) (X t i) * X t i k) a
  exact (analytic_inner_coords u (fun t => X t i) hu (hX i)).mul (hX i k)

private lemma analytic_triple_coords (u v w : ℝ → V)
    (hu : ∀ k : Fin 3, AnalyticAt ℝ (fun t => u t k) a)
    (hv : ∀ k : Fin 3, AnalyticAt ℝ (fun t => v t k) a)
    (hw : ∀ k : Fin 3, AnalyticAt ℝ (fun t => w t k) a) :
    AnalyticAt ℝ (fun t => triple (u t) (v t) (w t)) a := by
  have h (i j k : Fin 3) :
      AnalyticAt ℝ
        (fun t => u t i * (v t j * w t k - v t k * w t j)) a :=
    (hu i).mul (((hv j).mul (hw k)).sub ((hv k).mul (hw j)))
  unfold triple
  exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)

theorem witness_line (x y : Gas n) :
    AnalyticOnNhd ℝ (fun t => witness (center (drawing x y t))) univ := by
  intro a _
  let X : ℝ → Gas n := fun t => center (drawing x y t)
  let u : ℝ → V := fun t => gram (X t) probe
  let v : ℝ → V := fun t => gram (X t) (u t)
  let w : ℝ → V := fun t => gram (X t) (v t)
  have hX : ∀ (i : Idx n) (k : Fin 3),
      AnalyticAt ℝ (fun t => X t i k) a :=
    analytic_center_drawing x y a
  have hp : ∀ k : Fin 3, AnalyticAt ℝ (fun _ : ℝ => probe k) a := by
    intro k
    apply analyticAt_const
  have hu : ∀ k : Fin 3, AnalyticAt ℝ (fun t => u t k) a :=
    analytic_gram_coord X (fun _ => probe) hX hp
  have hv : ∀ k : Fin 3, AnalyticAt ℝ (fun t => v t k) a :=
    analytic_gram_coord X u hX hu
  have hw : ∀ k : Fin 3, AnalyticAt ℝ (fun t => w t k) a :=
    analytic_gram_coord X v hX hv
  exact analytic_triple_coords u v w hu hv hw

end PrincipalAxes

end Landau
