-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory in
private theorem gaussian_pair_distinct {n : ℕ} (i j : Idx n) (hij : i ≠ j) :
    ∀ᵐ x ∂Measure.pi (fun _ : Idx n => stdGaussian V), x i ≠ x j := by
  let μ := stdGaussian V
  let _ : NullSingletonClass μ := normalV_null
  let ν := fun _ : Idx n => μ
  have hind : iIndepFun (fun (k : Idx n) (v : Gas n) => v k) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hind.indepFun (i := i) (j := j) hij).map_prod_eq_prod_map_map
    (measurePreserving_eval ν i).measurable.aemeasurable
    (measurePreserving_eval ν j).measurable.aemeasurable
  rw [(measurePreserving_eval ν i).map_eq, (measurePreserving_eval ν j).map_eq] at h
  have hpair : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    have hset : MeasurableSet {z : V × V | z.1 ≠ z.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact Filter.Eventually.of_forall fun x => by
      change ∀ᵐ y ∂μ, x ≠ y
      rw [ae_iff]
      have he : {y : V | ¬ x ≠ y} = {x} := by ext y; simp [eq_comm]
      rw [he, measure_singleton]
  rw [← h] at hpair
  exact ae_of_ae_map (f := fun v : Gas n => (v i, v j)) (p := fun z : V × V => z.1 ≠ z.2)
    ((measurePreserving_eval ν i).measurable.prodMk
      (measurePreserving_eval ν j).measurable).aemeasurable hpair

private theorem center_pair_ne {n : ℕ} (x : Gas n) (i j : Idx n)
    (hx : x i ≠ x j) : center x i ≠ center x j := by
  intro heq
  apply hx
  have h := congrArg (fun z : V => z + (Count n)⁻¹ • ∑ k, x k) heq
  simpa only [center, sub_add_cancel] using h

private theorem center_pair_energy_pos {n : ℕ} (x : Gas n) (i j : Idx n)
    (hx : center x i ≠ center x j) : 0 < energy (center x) := by
  have hpos (k : Idx n) (hk : center x k ≠ 0) :
      0 < energy (center x) := by
    unfold energy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hk) 2)
      (Finset.single_le_sum (f := fun l => ‖center x l‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ k))
  by_cases hi : center x i = 0
  · exact hpos j (fun hj => hx (hi.trans hj.symm))
  · exact hpos i hi

private theorem gasRadial_pair_ne {n : ℕ} (x : Gas n) (i j : Idx n)
    (hx : x i ≠ x j) : gasRadial x i ≠ gasRadial x j := by
  have hc := center_pair_ne x i j hx
  have he := center_pair_energy_pos x i j hc
  have hn : 0 < Count n := by
    unfold Count
    positivity
  let r := √(3 * Count n) / √(energy (center x))
  have hr : 0 < r := by
    unfold r
    positivity
  change r • center x i ≠ r • center x j
  intro heq
  have hz : r • (center x i - center x j) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact heq
  exact hc (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hr.ne'))

private theorem gasRadial_pair_measurable (n : ℕ) :
    Measurable (gasRadial (n := n)) := by
  unfold gasRadial energy center
  fun_prop

theorem shell_distinct {n : ℕ} (i j : Idx n) (hij : i ≠ j) :
    ∀ᵐ x ∂πN n, x i ≠ x j := by
  have heq : MeasurableSet {x : Gas n | x i = x j} :=
    (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
  have hm : MeasurableSet {x : Gas n | x i ≠ x j} := heq.compl
  rw [πN, ae_map_iff (gasRadial_pair_measurable n).aemeasurable hm]
  filter_upwards [gaussian_pair_distinct i j hij] with x hx
  exact gasRadial_pair_ne x i j hx

end Landau
