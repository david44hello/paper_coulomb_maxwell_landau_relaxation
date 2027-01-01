-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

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

theorem joint_data (hf : Profile R δ a f) (i : ↥A) :
    Measurable (joint (A := A) f) ∧ (∀ y : Data A, joint f y ∈ Icc (0:ℝ) 1) ∧
    Measurable (without f i) ∧ (∀ y, without f i y ∈ Icc (0:ℝ) 1) ∧
    ∀ y, without f i y ≠ 0 → ∀ j, j ≠ i → y j ∈ slab R δ a := by
  have hmul : ∀ {b c : ℝ}, b ∈ Icc (0:ℝ) 1 → c ∈ Icc (0:ℝ) 1 →
      b * c ∈ Icc (0:ℝ) 1 := by
    intro b c hb hc
    refine ⟨mul_nonneg hb.1 hc.1, ?_⟩
    calc
      b * c ≤ 1 * c := mul_le_mul_of_nonneg_right hb.2 hc.1
      _ = c := one_mul c
      _ ≤ 1 := hc.2
  have hprod (s : Finset ↥A) :
      Measurable (fun y : Data A => ∏ j ∈ s, f (y j) ^ 2) ∧
      ∀ y : Data A, (∏ j ∈ s, f (y j) ^ 2) ∈ Icc (0:ℝ) 1 := by
    simp only [pow_two]
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      have hcoord : Measurable (fun y : Data A => f (y j)) :=
        hf.smooth.continuous.measurable.comp (measurable_pi_apply j)
      refine ⟨(hcoord.mul hcoord).mul ih.1, ?_⟩
      intro y
      exact hmul (hmul (hf.range (y j)) (hf.range (y j))) (ih.2 y)
  obtain ⟨hm, hb⟩ := hprod Finset.univ
  obtain ⟨hm', hb'⟩ := hprod (Finset.univ.erase i)
  refine ⟨hm, hb, hm', hb', ?_⟩
  intro y hy j hji
  by_contra hj
  apply hy
  unfold without
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  simp [hf.outside (y j) hj]

end Cluster

end Landau
