-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ExpoTail
public import Landau.WeightLower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma eb_count_one (n : ℕ) : 1 ≤ Count n := by
  unfold Count
  exact_mod_cast (show 1 ≤ n + 2 by omega)

private lemma eb_count_pos (n : ℕ) : 0 < Count n :=
  lt_of_lt_of_le zero_lt_one (eb_count_one n)

private def ebA (β a L : ℝ) : ℝ :=
  tailFactor β a * exp (-(a / 2) * (L / 7) ^ (β / 2))

private lemma ebA_nonneg (β a L : ℝ) : 0 ≤ ebA β a L := by
  have ht : 0 ≤ tailFactor β a := le_trans zero_le_one (le_max_left _ _)
  exact mul_nonneg ht (Real.exp_pos _).le

private lemma eb_sq_rpow {X : ℝ} (hx : 0 ≤ X) (β : ℝ) :
    (X ^ 2) ^ (β / 2) = X ^ β := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num <;> ring]

private lemma eb_tail_point {β a L X : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hL : 48 ≤ L) (hx : 0 ≤ X) :
    (if L < X ^ 2 then X ^ 2 else 0) ≤ ebA β a L * exp (a * X ^ β) := by
  split_ifs with ht
  · have hp : (L / 7) ^ (β / 2) ≤ X ^ β := by
      rw [← eb_sq_rpow hx β]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hf : 0 ≤ tailFactor β a := le_trans zero_le_one (le_max_left _ _)
    refine (norm_exp_point hb ha hx).trans ?_
    unfold ebA
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hf
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hp ha.le]
  · exact mul_nonneg (ebA_nonneg β a L) (Real.exp_pos _).le

private lemma eb_bad_weight {n : ℕ} {β a L : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hL : 48 ≤ L)
    {x : Gas n} (hx : x ∈ bad n L) :
    1 ≤ 2 * ebA β a L * expWeight β a x := by
  have hc := eb_count_pos n
  have hbad : 3 / 2 * Count n <
      ∑ i, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0 := hx
  have hs : 3 / 2 * Count n <
      ebA β a L * ∑ i, exp (a * ‖x i‖ ^ β) := by
    refine hbad.trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => eb_tail_point hb ha hL (norm_nonneg (x i))
  unfold expWeight
  rw [← mul_div_assoc, le_div_iff₀ hc, one_mul, mul_assoc (2 : ℝ)]
  linarith only [hc, hs]

private lemma eb_bad_measurable (n : ℕ) (L : ℝ) :
    MeasurableSet (bad n L) := by
  have hm (s : Finset (Idx n)) :
      Measurable (fun x : Gas n =>
        ∑ i ∈ s, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hq : Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by fun_prop
      have hs : MeasurableSet {x : Gas n | L < ‖x i‖ ^ 2} :=
        measurableSet_lt measurable_const hq
      have ht : Measurable (fun x : Gas n =>
          if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) :=
        Measurable.ite hs hq measurable_const
      exact ht.add ih
  unfold bad
  exact measurableSet_lt measurable_const (hm Finset.univ)

private lemma eb_eta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ eta y := by
  rcases hy.eq_or_lt with he | hp
  · rw [← he]
    simp [eta]
  · have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hp.ne'] at hh
    unfold eta
    linarith

private lemma eb_log_bound {y : ℝ} (hy : 0 ≤ y) :
    y * max (log y) 0 ≤ eta y + y := by
  rcases le_total (log y) 0 with hn | hp
  · rw [max_eq_right hn, mul_zero]
    exact add_nonneg (eb_eta_nonneg hy) hy
  · rw [max_eq_left hp]
    unfold eta
    linarith

private lemma eb_weight_nonneg {n : ℕ} (β a : ℝ) (x : Gas n) :
    0 ≤ expWeight β a x := by
  unfold expWeight
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (eb_count_pos n).le

private lemma eb_point {n : ℕ} {F : Field n} {β a L : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hL : 48 ≤ L)
    (x : Gas n) (hx : 0 ≤ F x) :
    (bad n L).indicator (fun v => F v * max (log (F v)) 0) x ≤
      2 * ebA β a L *
        (eta (F x) * expWeight β a x + F x * expWeight β a x) := by
  have hsum := add_nonneg (eb_eta_nonneg hx) hx
  rw [← add_mul, mul_left_comm (2 * ebA β a L) (eta (F x) + F x)]
  by_cases hmem : x ∈ bad n L
  · rw [Set.indicator_of_mem hmem]
    exact (eb_log_bound hx).trans
      (le_mul_of_one_le_right hsum (eb_bad_weight hb ha hL hmem))
  · rw [Set.indicator_of_notMem hmem]
    exact mul_nonneg hsum
      (mul_nonneg (mul_nonneg (by norm_num) (ebA_nonneg β a L))
        (eb_weight_nonneg β a x))

private lemma eb_coordinate_integrable {n : ℕ} {G : Field n}
    (hi : Integrable G (πN n)) {β a : ℝ} (hb : 0 < β) (ha : 0 < a)
    (i : Idx n) :
    Integrable (fun x : Gas n => exp (a * ‖x i‖ ^ β) * G x) (πN n) := by
  let B := exp (a * (3 * Count n) ^ (β / 2))
  have hm : Measurable (fun x : Gas n => exp (a * ‖x i‖ ^ β)) := by
    fun_prop
  refine (hi.norm.const_mul B).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [gas_shell n] with x hx
  have hs : ‖x i‖ ^ 2 ≤ 3 * Count n := by
    rw [← hx.1]
    unfold energy
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hp : ‖x i‖ ^ β ≤ (3 * Count n) ^ (β / 2) := by
    rw [← eb_sq_rpow (norm_nonneg (x i)) β]
    exact Real.rpow_le_rpow (sq_nonneg _) hs (by positivity)
  change ‖exp (a * ‖x i‖ ^ β) * G x‖ ≤ B * ‖G x‖
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ha.le)

private lemma eb_average {n : ℕ} {G : Field n}
    (hi : Integrable G (πN n)) {β a : ℝ} (hb : 0 < β) (ha : 0 < a) :
    Integrable (fun x => G x * expWeight β a x) (πN n) ∧
    (∫ x, G x * expWeight β a x ∂πN n) =
      (Count n)⁻¹ * ∑ i : Idx n,
        ∫ x : Gas n, exp (a * ‖x i‖ ^ β) * G x ∂πN n := by
  let f (i : Idx n) (x : Gas n) := exp (a * ‖x i‖ ^ β) * G x
  have hfi (i : Idx n) : Integrable (f i) (πN n) :=
    eb_coordinate_integrable hi hb ha i
  have hsum (s : Finset (Idx n)) :
      Integrable (fun x => ∑ i ∈ s, f i x) (πN n) ∧
      (∫ x, ∑ i ∈ s, f i x ∂πN n) =
        ∑ i ∈ s, ∫ x, f i x ∂πN n := by
    induction s using Finset.induction_on with
    | empty =>
      letI : IsProbabilityMeasure (πN n) := gas_probability n
      simp only [Finset.sum_empty]
      exact ⟨integrable_const (0 : ℝ), by simp⟩
    | @insert i s hi' ih =>
      simp only [Finset.sum_insert hi']
      refine ⟨(hfi i).add ih.1, ?_⟩
      rw [integral_add (hfi i) ih.1, ih.2]
  have heq : (fun x => G x * expWeight β a x) =
      (fun x => (Count n)⁻¹ * ∑ i, f i x) := by
    funext x
    simp only [expWeight, f, ← Finset.sum_mul]
    ring
  rw [heq]
  obtain ⟨hint, he⟩ := hsum Finset.univ
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, he] <;> rfl

private lemma eb_coordinate_moment {n : ℕ} {F : Field n}
    (hg : Good F) (β a : ℝ) (i : Idx n) :
    (∫ x : Gas n, exp (a * ‖x i‖ ^ β) * F x ∂πN n) =
      expMoment F β a := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  let g : Field n := fun x => exp (a * ‖x 0‖ ^ β) * F x
  have hm : Measurable (fun x : Gas n => exp (a * ‖x 0‖ ^ β)) := by
    fun_prop
  have hgm : Measurable g := hm.mul hg.1.meas
  have hp := gas_permute e
  have he : e 0 = i := Equiv.swap_apply_left _ _
  calc
    _ = ∫ x : Gas n, g (x ∘ e) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hg.2.1 e] with x hx
      change exp (a * ‖x i‖ ^ β) * F x =
        exp (a * ‖x (e 0)‖ ^ β) * F (x ∘ e)
      rw [he, hx]
    _ = ∫ x, g x ∂(πN n).map (fun v : Gas n => v ∘ e) :=
      (integral_map hp.measurable.aemeasurable hgm.aestronglyMeasurable).symm
    _ = expMoment F β a := by
      rw [hp.map_eq] <;> rfl

private lemma eb_density_average {n : ℕ} {F : Field n}
    (hg : Good F) {β a : ℝ} (hb : 0 < β) (ha : 0 < a) :
    (∫ x, F x * expWeight β a x ∂πN n) = expMoment F β a := by
  rw [(eb_average (density_integrable hg.1) hb ha).2]
  simp only [eb_coordinate_moment hg β a]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (Idx n) : ℝ) = Count n by simp [Idx, Count],
    ← mul_assoc, inv_mul_cancel₀ (eb_count_pos n).ne', one_mul]

private lemma eb_integral_bound {n : ℕ} {F : Field n} (hg : Good F)
    {L β a : ℝ} (hb : 0 < β) (ha : 0 < a) (hL : 48 ≤ L) :
    (∫ x in bad n L, F x * max (log (F x)) 0 ∂πN n) ≤
      2 * ebA β a L *
        ((∫ x, eta (F x) * expWeight β a x ∂πN n) + expMoment F β a) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hf := density_integrable hg.1
  have hH : Integrable (fun x => F x * log (F x)) (πN n) := hg.2.2
  have hη : Integrable (fun x => eta (F x)) (πN n) :=
    (hH.sub hf).add (integrable_const (1 : ℝ))
  have hiη := (eb_average hη hb ha).1
  have hiF := (eb_average hf hb ha).1
  rw [← integral_indicator (eb_bad_measurable n L)]
  calc
    _ ≤ ∫ x, 2 * ebA β a L *
        (eta (F x) * expWeight β a x + F x * expWeight β a x) ∂πN n := by
      refine integral_mono_of_nonneg ?_ ((hiη.add hiF).const_mul _) ?_
      · filter_upwards [hg.1.nonneg] with x hx
        by_cases hmem : x ∈ bad n L
        · rw [Set.indicator_of_mem hmem]
          exact mul_nonneg hx (le_max_right _ _)
        · rw [Set.indicator_of_notMem hmem]
          exact le_rfl
      · filter_upwards [hg.1.nonneg] with x hx
        exact eb_point hb ha hL x hx
    _ = _ := by
      rw [integral_const_mul, integral_add hiη hiF, eb_density_average hg hb ha]

theorem bad_exp {n : ℕ} {F : Field n} (hg : Good F) {L β a : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hL : 48 ≤ L) :
    badEntropy F L ≤ 2 * tailFactor β a * exp (-(a/2)*(L/7)^(β/2)) * totalExp F β a := by
  have hc := eb_count_pos n
  have hm : 0 ≤ expMoment F β a :=
    le_trans zero_le_one (exp_lower hg hb ha).1
  have hA : 0 ≤ 2 * ebA β a L :=
    mul_nonneg (by norm_num) (ebA_nonneg β a L)
  calc
    badEntropy F L ≤
        (2 * ebA β a L *
          ((∫ x, eta (F x) * expWeight β a x ∂πN n) + expMoment F β a)) /
          Count n :=
      div_le_div_of_nonneg_right (eb_integral_bound hg hb ha hL) hc.le
    _ = 2 * ebA β a L *
        (weighted F (expWeight β a) + expMoment F β a / Count n) := by
      unfold weighted
      rw [mul_div_assoc, add_div]
    _ ≤ 2 * ebA β a L * (weighted F (expWeight β a) + expMoment F β a) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_self hm (eb_count_one n))) hA
    _ = 2 * tailFactor β a * exp (-(a/2)*(L/7)^(β/2)) * totalExp F β a := by
      unfold ebA totalExp
      ring

end Landau
