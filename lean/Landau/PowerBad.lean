-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.EntropyBasic
public import Landau.EnergyMoment

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pb_count (n : ℕ) : 2 ≤ Count n := by
  unfold Count
  push_cast
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

private lemma pb_eta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ eta y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simp [eta]
  have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ha
  have hb := mul_le_mul_of_nonneg_left ha hy
  rw [mul_sub, mul_inv_cancel₀ h.ne', mul_one] at hb
  unfold eta
  linarith

private lemma pb_log_le {y : ℝ} (hy : 0 ≤ y) :
    y * max (log y) 0 ≤ eta y + y := by
  rcases le_total (log y) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact add_nonneg (pb_eta_nonneg hy) hy
  · rw [max_eq_left h]
    unfold eta
    linarith

private lemma pb_weight_nonneg {n : ℕ} (k : ℝ) (x : Gas n) :
    0 ≤ powerWeight k x := by
  have hn : 0 ≤ Count n := by linarith [pb_count n]
  unfold powerWeight
  exact add_nonneg zero_le_one
    (div_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (norm_nonneg (x i)) _) hn)

private lemma pb_large_term {r L k : ℝ} (hr : 0 ≤ r)
    (hk : 1 < k) (hL : 0 < L) :
    (if L < r ^ 2 then r ^ 2 else 0) ≤
      L ^ (-(k-1)) * r ^ (2*k) := by
  split_ifs with h
  · have hp := Real.rpow_le_rpow hL.le h.le (sub_nonneg.mpr hk.le)
    have hq : r ^ 2 * L ^ (k-1) ≤ r ^ (2*k) := by
      calc
        r ^ 2 * L ^ (k-1) ≤ r ^ 2 * (r ^ 2) ^ (k-1) :=
          mul_le_mul_of_nonneg_left hp (sq_nonneg r)
        _ = (r ^ 2) ^ ((1 : ℝ) + (k-1)) := by
          rw [Real.rpow_add (hL.trans h), Real.rpow_one]
        _ = (r ^ 2) ^ k := by
          rw [show (1 : ℝ) + (k-1) = k by ring]
        _ = r ^ (2*k) := by
          rw [Real.rpow_mul hr, Real.rpow_two]
    rw [Real.rpow_neg hL.le, mul_comm ((L ^ (k-1))⁻¹), ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2 hq
  · exact mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hr _)

private lemma pb_bad_weight {n : ℕ} {L k : ℝ} (hk : 1 < k)
    (hL : 0 < L) {x : Gas n} (hx : x ∈ bad n L) :
    1 ≤ L ^ (-(k-1)) * powerWeight k x := by
  have hn : 0 < Count n := by linarith [pb_count n]
  change 3 / 2 * Count n <
    (∑ i, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) at hx
  have hs : Count n ≤ L ^ (-(k-1)) * ∑ i, ‖x i‖ ^ (2*k) := by
    rw [Finset.mul_sum]
    calc
      Count n ≤ 3 / 2 * Count n := by linarith
      _ ≤ ∑ i, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0 := hx.le
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        pb_large_term (norm_nonneg (x i)) hk hL
  unfold powerWeight
  calc
    1 ≤ L ^ (-(k-1)) * (∑ i, ‖x i‖ ^ (2*k)) / Count n := by
      apply (le_div_iff₀ hn).2
      rw [one_mul]
      exact hs
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hL.le _)

private lemma pb_bad_measurable (n : ℕ) (L : ℝ) :
    MeasurableSet (bad n L) := by
  classical
  have hterm (i : Idx n) :
      Measurable (fun x : Gas n =>
        if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) := by
    have hm : Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const
  have hsum (s : Finset (Idx n)) :
      Measurable (fun x : Gas n =>
        ∑ i ∈ s, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  unfold bad
  exact measurableSet_lt measurable_const (hsum Finset.univ)

private lemma pb_coord_measurable {n : ℕ} (i : Idx n) (k : ℝ) :
    Measurable (fun x : Gas n => ‖x i‖ ^ (2*k)) := by
  fun_prop

private lemma pb_coord_integrable {n : ℕ} {g : Field n}
    (hg : Integrable g (πN n)) {k : ℝ} (hk : 1 < k) (i : Idx n) :
    Integrable (fun x => ‖x i‖ ^ (2*k) * g x) (πN n) := by
  refine (hg.norm.const_mul ((√(3 * Count n)) ^ (2*k))).mono'
    ((pb_coord_measurable i k).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [gas_shell n] with x hx
  have hi : ‖x i‖ ^ 2 ≤ 3 * Count n := by
    rw [← hx.1]
    unfold energy
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hr : ‖x i‖ ≤ √(3 * Count n) := by
    simpa only [Real.sqrt_sq (norm_nonneg (x i))] using Real.sqrt_le_sqrt hi
  change ‖‖x i‖ ^ (2*k) * g x‖ ≤ (√(3 * Count n)) ^ (2*k) * ‖g x‖
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) hr (by linarith)) (norm_nonneg _)

private lemma pb_sum_integral {n : ℕ} {g : Field n}
    (hg : Integrable g (πN n)) {k : ℝ} (hk : 1 < k)
    (s : Finset (Idx n)) :
    Integrable (fun x => ∑ i ∈ s, ‖x i‖ ^ (2*k) * g x) (πN n) ∧
    (∫ x, ∑ i ∈ s, ‖x i‖ ^ (2*k) * g x ∂πN n) =
      ∑ i ∈ s, ∫ x, ‖x i‖ ^ (2*k) * g x ∂πN n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := pb_coord_integrable hg hk i
    constructor
    · exact h.add ih.1
    · rw [integral_add h ih.1, ih.2]

private lemma pb_weight_integral {n : ℕ} {g : Field n}
    (hg : Integrable g (πN n)) {k : ℝ} (hk : 1 < k) :
    Integrable (fun x => g x * powerWeight k x) (πN n) ∧
    (∫ x, g x * powerWeight k x ∂πN n) =
      (∫ x, g x ∂πN n) +
        (Count n)⁻¹ * ∑ i : Idx n, ∫ x, ‖x i‖ ^ (2*k) * g x ∂πN n := by
  have hs := pb_sum_integral hg hk Finset.univ
  have heq : (fun x => g x * powerWeight k x) =
      (fun x => g x + (Count n)⁻¹ * ∑ i, ‖x i‖ ^ (2*k) * g x) := by
    funext x
    unfold powerWeight
    rw [← Finset.sum_mul]
    ring
  rw [heq]
  have hi := hs.1.const_mul (Count n)⁻¹
  constructor
  · exact hg.add hi
  · rw [integral_add hg hi, integral_const_mul, hs.2]

private lemma pb_coord_moment {n : ℕ} {F : Field n} (hg : Good F)
    (k : ℝ) (i : Idx n) :
    (∫ x, ‖x i‖ ^ (2*k) * F x ∂πN n) = moment (πN n) F k := by
  let e : Equiv.Perm (Idx n) := Equiv.swap (0 : Idx n) i
  let f : Field n := fun x => ‖x 0‖ ^ (2*k) * F x
  have hm : Measurable f :=
    (pb_coord_measurable (0 : Idx n) k).mul hg.1.meas
  have hp := gas_permute e
  calc
    (∫ x, ‖x i‖ ^ (2*k) * F x ∂πN n) =
        ∫ x : Gas n, f (x ∘ e) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hg.2.1 e] with x hx
      change ‖x i‖ ^ (2*k) * F x = ‖x (e 0)‖ ^ (2*k) * F (x ∘ e)
      rw [hx, show e 0 = i from Equiv.swap_apply_left _ _]
    _ = ∫ x, f x ∂(πN n).map (fun x : Gas n => x ∘ e) :=
      (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂πN n := by rw [hp.map_eq]
    _ = moment (πN n) F k := rfl

private lemma pb_weight_mass {n : ℕ} {F : Field n} (hg : Good F)
    {k : ℝ} (hk : 1 < k) :
    (∫ x, F x * powerWeight k x ∂πN n) = 1 + moment (πN n) F k := by
  have hn : 0 < Count n := by linarith [pb_count n]
  have hc : (Finset.univ : Finset (Idx n)).card = n + 2 := by
    simp [Idx]
  rw [(pb_weight_integral (density_integrable hg.1) hk).2, hg.1.mass]
  simp only [pb_coord_moment hg k, Finset.sum_const, hc, nsmul_eq_mul]
  change 1 + (Count n)⁻¹ * (Count n * moment (πN n) F k) =
    1 + moment (πN n) F k
  rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

private lemma pb_eta_integrable {n : ℕ} {F : Field n} (hg : Good F) :
    Integrable (fun x => eta (F x)) (πN n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hf : Integrable (fun x => F x * log (F x)) (πN n) := hg.2.2
  exact (hf.sub (density_integrable hg.1)).add (integrable_const (1 : ℝ))

private lemma pb_integral_le {n : ℕ} {F : Field n} (hg : Good F)
    {L k : ℝ} (hk : 1 < k) (hL : 0 < L) :
    (∫ x in bad n L, F x * max (log (F x)) 0 ∂πN n) ≤
      L ^ (-(k-1)) * ((∫ x, eta (F x) * powerWeight k x ∂πN n) +
        (1 + moment (πN n) F k)) := by
  let c : ℝ := L ^ (-(k-1))
  let u : Field n := fun x =>
    eta (F x) * powerWeight k x + F x * powerWeight k x
  let a : Field n := (bad n L).indicator
    (fun x => F x * max (log (F x)) 0)
  have hc : 0 ≤ c := Real.rpow_nonneg hL.le _
  have hew := (pb_weight_integral (pb_eta_integrable hg) hk).1
  have hfw := (pb_weight_integral (density_integrable hg.1) hk).1
  have hu : Integrable u (πN n) := hew.add hfw
  have hu0 (x : Gas n) (hx : 0 ≤ F x) : 0 ≤ u x := by
    exact add_nonneg
      (mul_nonneg (pb_eta_nonneg hx) (pb_weight_nonneg k x))
      (mul_nonneg hx (pb_weight_nonneg k x))
  have hle : ∀ᵐ x ∂πN n, a x ≤ c * u x := by
    filter_upwards [hg.1.nonneg] with x hx
    by_cases hb : x ∈ bad n L
    · simp only [a, Set.indicator, if_pos hb]
      calc
        F x * max (log (F x)) 0 ≤ eta (F x) + F x := pb_log_le hx
        _ ≤ (eta (F x) + F x) * (c * powerWeight k x) :=
          le_mul_of_one_le_right (add_nonneg (pb_eta_nonneg hx) hx)
            (pb_bad_weight hk hL hb)
        _ = c * u x := by
          dsimp only [u]
          ring
    · simp only [a, Set.indicator, if_neg hb]
      exact mul_nonneg hc (hu0 x hx)
  calc
    (∫ x in bad n L, F x * max (log (F x)) 0 ∂πN n) =
        ∫ x, a x ∂πN n := by
      dsimp only [a]
      rw [integral_indicator (pb_bad_measurable n L)]
    _ ≤ ∫ x, c * u x ∂πN n := by
      by_cases ha : Integrable a (πN n)
      · exact integral_mono_ae ha (hu.const_mul c) hle
      · rw [integral_undef ha]
        apply integral_nonneg_of_ae
        filter_upwards [hg.1.nonneg] with x hx
        exact mul_nonneg hc (hu0 x hx)
    _ = _ := by
      dsimp only [c, u]
      rw [integral_const_mul, integral_add hew hfw, pb_weight_mass hg hk]

theorem bad_power {n : ℕ} {F : Field n} (hg : Good F) {L k : ℝ}
    (hk : 1 < k) (hL : 48 ≤ L) :
    badEntropy F L ≤ 2 * 7 ^ (k-1) * L ^ (-(k-1)) * totalPower F k := by
  have hn2 := pb_count n
  have hn : 0 < Count n := by linarith
  have hLp : 0 < L := by linarith
  have hc : 0 ≤ L ^ (-(k-1)) := Real.rpow_nonneg hLp.le _
  have he : ∀ᵐ x ∂πN n, energy x = 3 * Count n := by
    filter_upwards [gas_shell n] with x hx
    exact hx.1
  have hm : 1 ≤ moment (πN n) F k :=
    moment_lower hg.1 hg.2.1 (fun e => gas_permute e) he (by linarith) hk
  have hm0 : 0 ≤ moment (πN n) F k := by linarith
  have hw : 0 ≤ weighted F (powerWeight k) := by
    unfold weighted
    refine div_nonneg (integral_nonneg_of_ae ?_) hn.le
    filter_upwards [hg.1.nonneg] with x hx
    exact mul_nonneg (pb_eta_nonneg hx) (pb_weight_nonneg k x)
  have hmn : (1 + moment (πN n) F k) / Count n ≤ moment (πN n) F k := by
    apply (div_le_iff₀ hn).2
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hn2)]
  have h7 : (1 : ℝ) ≤ 7 ^ (k-1) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have ht : 0 ≤ totalPower F k := add_nonneg hw hm0
  calc
    badEntropy F L ≤
        L ^ (-(k-1)) * (weighted F (powerWeight k) +
          (1 + moment (πN n) F k) / Count n) := by
      unfold badEntropy weighted
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (pb_integral_le hg hk hLp) hn.le
    _ ≤ L ^ (-(k-1)) * totalPower F k := by
      unfold totalPower
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmn) hc
    _ ≤ 2 * 7 ^ (k-1) * L ^ (-(k-1)) * totalPower F k := by
      apply mul_le_mul_of_nonneg_right _ ht
      exact le_mul_of_one_le_left hc (by linarith)

end Landau
