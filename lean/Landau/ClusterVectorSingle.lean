-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjectBase
public import Landau.TicketOne

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private lemma integral_unique_data {ι : Type} [Fintype ι] [Unique ι]
    (F : (ι → V) → ℝ) (hF : Measurable F) :
    (∫ y : ι → V, F y) = ∫ v : V, F (fun _ => v) := by
  let e : (ι → V) → V := fun y => y default
  let c : V → (ι → V) := fun v _ => v
  have he : Measurable e := measurable_pi_apply (default : ι)
  have hc : Measurable c := by
    unfold c
    fun_prop
  have hvol : Measure.map e volume = (volume : Measure V) := by
    ext s hs
    rw [Measure.map_apply he hs]
    have hset : e ⁻¹' s = Set.pi Set.univ (fun _ : ι => s) := by
      ext y
      change y default ∈ s ↔ ∀ i ∈ (Set.univ : Set ι), y i ∈ s
      constructor
      · intro hy i _
        rw [Subsingleton.elim i (default : ι)]
        exact hy
      · intro hy
        exact hy default (Set.mem_univ _)
    rw [hset]
    change Measure.pi (fun _ : ι => (volume : Measure V))
      (Set.pi Set.univ (fun _ : ι => s)) = volume s
    rw [Measure.pi_pi, Fintype.prod_unique]
  have hce : ∀ y : ι → V, c (e y) = y := by
    intro y
    funext i
    exact congrArg y (Subsingleton.elim (default : ι) i)
  calc
    (∫ y : ι → V, F y) = ∫ y : ι → V, (F ∘ c) (e y) := by
      simp only [Function.comp_apply, hce]
    _ = ∫ v, (F ∘ c) v ∂Measure.map e volume :=
      (integral_map he.aemeasurable (hF.comp hc).aestronglyMeasurable).symm
    _ = ∫ v : V, F (fun _ => v) := by
      rw [hvol]
      rfl

theorem singleton_projection (proj : ProjectionLaw) (hn : 4 ≤ n) (i : Idx n)
    (g : V → ℝ) (hg : Measurable g) (hi : Integrable (fun x : Gas n => g (x i)) (πN n)) :
    (∫ x : Gas n, g (x i) ∂πN n) =
      ∫ v : V, (if ‖v‖^2 + ‖v‖^2/(Count n-1) < 3*Count n then
        exp (Peel.base (Count n) (Count n-1) 3 + (Peel.dim n-5)/2 *
        log (1 - (‖v‖^2 + ‖v‖^2/(Count n-1))/(3 * Count n))) else 0) * g v := by
  let A : Finset (Idx n) := {i}
  let j : ↥A := ⟨i, Finset.mem_singleton_self i⟩
  have hj : ∀ l : ↥A, l = j := by
    intro l
    apply Subtype.ext
    exact Finset.mem_singleton.mp l.property
  letI : Unique ↥A := ⟨⟨j⟩, hj⟩
  have hcard : A.card = 1 := Finset.card_singleton i
  obtain ⟨r⟩ := make_frame (A := A) (k := n - 1) (by
    rw [hcard]
    omega)
  obtain ⟨ν, hp⟩ := proj (by omega : 2 ≤ n - 1) r
  have hcount : Count (n - 1) = Count n - 1 := by
    have h := r.count
    rw [hcard, Nat.cast_one] at h
    exact eq_sub_of_add_eq h
  have htest : Measurable (fun y : Data A => g (y j)) :=
    hg.comp (measurable_pi_apply j)
  refine (project_test hp htest hi).2.trans ?_
  refine (integral_unique_data
    (fun y : Data A => reference (n - 1) y * g (y j))
    ((ref_meas (n - 1) A).mul htest)).trans ?_
  have hd : Peel.dim n - 3 - 2 = Peel.dim n - 5 := by ring
  apply integral_congr_ae
  filter_upwards with v
  have hu : used (n - 1) (A := A) (fun _ => v) =
      ‖v‖^2 + ‖v‖^2 / (Count n - 1) := by
    simp only [used, observed, Fintype.sum_unique, hcount]
  norm_num [reference, logRef, hu, hcard, hcount, hd]

end Cluster

end Landau
