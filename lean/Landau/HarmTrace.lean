-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

/-- Homogeneous polynomials of one degree are closed under finite sums. -/
private theorem hom_sum {m d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Field m)
    (hF : ∀ i, Hom m d (F i)) : Hom m d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Hom.zero d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Hom.add (hF i) ih

theorem trace_lower (hf : Hom n k f)
    (h : ∀ {l} {p : Field n}, Hom n l p → ∀ z, Hom n (l-1) (slopeAt p z))
    (e : Fin 3 → V) :
    Hom n (k-1-1) (fun x => centeredTrace f x e) := by
  have hs : Hom n (k-1-1) (∑ b : Fin 3, ∑ i : Idx n,
      slopeAt (slopeAt f (axisStep i (e b))) (axisStep i (e b))) :=
    hom_sum _ _ fun b => hom_sum _ _ fun i =>
      h (h hf (axisStep i (e b))) (axisStep i (e b))
  have he : (fun x => centeredTrace f x e) = ∑ b : Fin 3, ∑ i : Idx n,
      slopeAt (slopeAt f (axisStep i (e b))) (axisStep i (e b)) := by
    funext y
    simp only [Finset.sum_apply]
    rfl
  rw [he]
  exact hs

end Harmonics

end Landau
