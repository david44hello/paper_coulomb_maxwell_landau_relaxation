-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterBase
public import Landau.ClusterBulkIntegral
public import Landau.ClusterSlabSingular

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

private lemma uniform_base_pos (proj : ProjectionLaw) : 0 < baseConstant := by
  have h : 0 < bulkBase (Count 4) := by
    unfold bulkBase
    exact Real.exp_pos _
  exact h.trans_le (base_bound proj (n := 4) (by decide))

private lemma uniform_bulk_le (proj : ProjectionLaw) (hn : 4 ≤ n) (w : V) :
    bulkDensity n w ≤ baseConstant := by
  have hb : 0 ≤ bulkBase (Count n) := by
    unfold bulkBase
    exact (Real.exp_pos _).le
  have he : exp (-‖w‖^2 / 4) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith [sq_nonneg ‖w‖]
  calc
    bulkDensity n w ≤ bulkBase (Count n) * exp (-‖w‖^2 / 4) :=
      bulk_upper hn w
    _ ≤ bulkBase (Count n) := mul_le_of_le_one_right hb he
    _ ≤ baseConstant := base_bound proj hn

private lemma uniform_bulk_integral (proj : ProjectionLaw) (hn : 4 ≤ n)
    {g : V → ℝ} (hg : ∀ w, 0 ≤ g w) (hi : Integrable g volume) :
    (∫ w : V, bulkDensity n w * g w) ≤ baseConstant * (∫ w : V, g w) := by
  by_cases hw : Integrable (fun w : V => bulkDensity n w * g w) volume
  · rw [← integral_const_mul]
    refine integral_mono hw (hi.const_mul baseConstant) ?_
    intro w
    exact mul_le_mul_of_nonneg_right (uniform_bulk_le proj hn w) (hg w)
  · rw [integral_undef hw]
    exact mul_nonneg (uniform_base_pos proj).le (integral_nonneg hg)

private lemma uniform_singular_box (ha : 0 < α) (ha' : α ≤ 1)
    (he : 0 < ε) (v : V) :
    Boxed (fun w : V => singular α ε w v) (ε^(-α/2)) ∧
    Boxed ((Metric.ball v 1).indicator (fun w => singular α ε w v))
      (ε^(-α/2)) := by
  have hF : Boxed (fun w : V => singular α ε w v) (ε^(-α/2)) := by
    refine ⟨?_, fun w => limited_singular ha ha' he w v⟩
    unfold singular
    fun_prop
  refine ⟨hF, hF.meas.indicator measurableSet_ball, ?_⟩
  intro w
  by_cases hw : w ∈ Metric.ball v 1
  · rw [Set.indicator_of_mem hw]
    exact hF.bound w
  · rw [Set.indicator_of_notMem hw]
    exact ⟨le_rfl, (hF.bound w).1.trans (hF.bound w).2⟩

theorem uniform_singular (proj : ProjectionLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → ∀ i : Idx n, ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, T ∈ Icc (1/2:ℝ) 2 → ∀ v u : V,
      (∫ y : Gas n, singular α ε v (u + √T • y i) ∂πN n) ≤ C := by
  obtain ⟨C, hC, hball⟩ := ball_singular
  have hb := uniform_base_pos proj
  refine ⟨1 + baseConstant * (8*C), by positivity, ?_⟩
  intro n hn i α ha ha' ε he T ht v u
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let F : V → ℝ := fun w => singular α ε w v
  let b : V → V := fun w => u + √T • w
  let g : V → ℝ := fun w => (Metric.ball v 1).indicator F (b w)
  have hm : Measurable b := by
    unfold b
    fun_prop
  have hcoord : Measurable (fun y : Gas n => y i) :=
    measurable_pi_apply i
  obtain ⟨hF, hcut⟩ := uniform_singular_box ha ha' he v
  have hg : Boxed g (ε^(-α/2)) := hcut.precomp hm
  have hgi : Integrable (fun y : Gas n => g (y i)) (πN n) :=
    (hg.precomp hcoord).integrable
  have hfi : Integrable (fun y : Gas n => F (b (y i))) (πN n) :=
    ((hF.precomp hm).precomp hcoord).integrable
  have hunit : ∀ z : V, (∫ w in Metric.ball z 1, singular α ε w z) ≤ C := by
    intro z
    simpa only [Real.one_rpow, mul_one] using
      hball α ha ha' ε he z 1 one_pos
  have haff : (∫ w : V, g w) ≤ 8*C ∧ Integrable g volume :=
    affine_singular ha ha' he ht v u hunit
  have hnear : (∫ y : Gas n, g (y i) ∂πN n) ≤ baseConstant * (8*C) := by
    calc
      (∫ y : Gas n, g (y i) ∂πN n) =
          ∫ w : V, bulkDensity n w * g w :=
        singleton_projection proj hn i g hg.meas hgi
      _ ≤ baseConstant * (∫ w : V, g w) :=
        uniform_bulk_integral proj hn (fun w => (hg.bound w).1) haff.2
      _ ≤ baseConstant * (8*C) :=
        mul_le_mul_of_nonneg_left haff.1 hb.le
  have heq : (fun y : Gas n => singular α ε v (u + √T • y i)) =
      (fun y : Gas n => F (b (y i))) := by
    funext y
    dsimp only [F, b, singular]
    rw [norm_sub_rev v (u + √T • y i)]
  rw [heq]
  calc
    (∫ y : Gas n, F (b (y i)) ∂πN n) ≤
        ∫ y : Gas n, (1 + g (y i)) ∂πN n := by
      refine integral_mono hfi ((integrable_const (1 : ℝ)).add hgi) ?_
      intro y
      change F (b (y i)) ≤ 1 + (Metric.ball v 1).indicator F (b (y i))
      by_cases hw : b (y i) ∈ Metric.ball v 1
      · rw [Set.indicator_of_mem hw]
        exact le_add_of_nonneg_left zero_le_one
      · rw [Set.indicator_of_notMem hw, add_zero]
        rw [Metric.mem_ball, dist_eq_norm] at hw
        exact singular_far ha ha' he (le_of_not_gt hw)
    _ = 1 + (∫ y : Gas n, g (y i) ∂πN n) := by
      rw [integral_add (integrable_const (1 : ℝ)) hgi]
      simp
    _ ≤ 1 + baseConstant * (8*C) := add_le_add le_rfl hnear

end Cluster

end Landau
