-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterConditionalCompare
public import Landau.ClusterSingularUniform
public import Landau.ClusterBounds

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

def LocalWeight (R δ a : ℝ) (w : Data A → ℝ) : Prop :=
  Boxed w 1 ∧ ∀ y, w y ≠ 0 → confined R δ a y

theorem joint_local (hf : Profile R δ a f) (hA : Group R A) :
    LocalWeight R δ a (joint (A := A) f) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by have := hA.pair; omega)
  obtain ⟨hm,hb,_⟩ := joint_data hf (⟨i,hi⟩ : ↥A)
  refine ⟨⟨hm,hb⟩,?_⟩
  intro y hy j
  by_contra hj
  apply hy
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hf.outside (y j) hj])

theorem compare_local (hp : Polar r ν) {w : Data A → ℝ} (hw : LocalWeight R δ a w)
    {g : Field n} (hg : Continuous g) {C : ℝ}
    (hb : ∀ y, confined R δ a y → avg r g y ≤ C) :
    (∫ x, w (readout A x) * g x ∂πN n) ≤ C * ∫ x, w (readout A x) ∂πN n := by
  let _ := gas_probability n
  have hi := (hw.1.precomp (readout_meas A)).integrable (μ := πN n)
  have hgi := memLp_one_iff_integrable.mp (shell_bounded hg 1)
  have hm : Measurable (fun x => w (readout A x) * g x) :=
    (hw.1.meas.comp (readout_meas A)).mul hg.measurable
  refine compare_average hp w g C hw.1.meas hi hg.measurable
    (hgi.mono hm.aestronglyMeasurable ?_) ?_
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (hw.1.bound _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw.1.bound _).2
  · intro y
    by_cases hy : w y = 0
    · simp [hy]
    · rw [mul_comm (w y)]
      exact mul_le_mul_of_nonneg_right (hb y (hw.2 y hy)) (hw.1.bound _).1

theorem singular_cont (α : ℝ) (he : 0 < ε) (i j : Idx n) :
    Continuous (fun x : Gas n => singular α ε (x i) (x j)) := by
  unfold singular
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    exact Or.inl (ne_of_gt (by positivity))

theorem mixed_singular_bound (proj : ProjectionLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
    {ν : Measure (Data A)} {R δ a α ε : ℝ} {w : Data A → ℝ},
    Polar r ν → Regime R δ a → Group R A → LocalWeight R δ a w →
    0 < α → α ≤ 1 → 0 < ε → ∀ i ∈ A, ∀ j ∉ A,
    (∫ x, w (readout A x) * singular α ε (x i) (x j) ∂πN n) ≤
      C * ∫ x, w (readout A x) ∂πN n := by
  obtain ⟨C,hC,hb⟩ := uniform_singular proj
  refine ⟨C,hC,?_⟩
  intro n m A r ν R δ a α ε w hp h hA hw ha ha' he i hi j hj
  apply compare_local hp hw (singular_cont α he i j)
  intro y hy
  have hm := (group_counts h.large hA r).2.2.2.1
  have hT := (confined_reference h hA r hy).2.2.1
  simp only [avg, fill, dite_eq_left hi, dite_eq_right hj]
  exact hb m hm (r.back j) α ha ha' ε he _ hT _ _

end Cluster

end Landau
