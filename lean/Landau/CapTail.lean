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

private def capTerm {n : ℕ} (F : Field n) (t : ℝ) (i : Idx n) (x : Gas n) : ℝ :=
  if t < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 * F x else 0

private lemma cap_sq_measurable {n : ℕ} (i : Idx n) :
    Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by
  have h : Continuous (fun x : Gas n => ‖x i‖ ^ 2) := by fun_prop
  exact h.measurable

private lemma capTerm_measurable {n : ℕ} {F : Field n} (hf : Measurable F)
    (t : ℝ) (i : Idx n) : Measurable (capTerm F t i) := by
  have hs : MeasurableSet {x : Gas n | t < ‖x i‖ ^ 2} :=
    measurableSet_lt measurable_const (cap_sq_measurable i)
  unfold capTerm
  exact Measurable.ite hs ((cap_sq_measurable i).mul hf) measurable_const

private lemma cap_bad_measurable (n : ℕ) (L : ℝ) :
    MeasurableSet (bad n L) := by
  have hm : ∀ s : Finset (Idx n),
      Measurable (fun x : Gas n =>
        ∑ i ∈ s, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact measurable_const
    | @insert i s hi ih =>
        have hs : MeasurableSet {x : Gas n | L < ‖x i‖ ^ 2} :=
          measurableSet_lt measurable_const (cap_sq_measurable i)
        have hmi : Measurable (fun x : Gas n =>
            if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) :=
          Measurable.ite hs (cap_sq_measurable i) measurable_const
        simp only [Finset.sum_insert hi]
        exact hmi.add ih
  unfold bad
  exact measurableSet_lt measurable_const (hm Finset.univ)

private lemma capTerm_nonneg {n : ℕ} {F : Field n} {x : Gas n}
    (hf : 0 ≤ F x) (t : ℝ) (i : Idx n) : 0 ≤ capTerm F t i x := by
  unfold capTerm
  split
  · exact mul_nonneg (sq_nonneg _) hf
  · exact le_rfl

private lemma capTerm_integrable {n : ℕ} {F : Field n}
    (hd : Density (πN n) F) (t : ℝ) (i : Idx n) :
    Integrable (capTerm F t i) (πN n) := by
  refine ((density_integrable hd).const_mul (3 * Count n)).mono'
    (capTerm_measurable hd.meas t i).aestronglyMeasurable ?_
  filter_upwards [gas_shell n, hd.nonneg] with x hx hf
  have hi : ‖x i‖ ^ 2 ≤ 3 * Count n := by
    calc
      ‖x i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 3 * Count n := hx.1
  change ‖capTerm F t i x‖ ≤ 3 * Count n * F x
  rw [Real.norm_eq_abs, abs_of_nonneg (capTerm_nonneg hf t i)]
  unfold capTerm
  split
  · exact mul_le_mul_of_nonneg_right hi hf
  · exact mul_nonneg ((sq_nonneg _).trans hi) hf

private lemma capTerm_integral {n : ℕ} {F : Field n} (hg : Good F)
    (t : ℝ) (i : Idx n) :
    (∫ x, capTerm F t i x ∂πN n) = tail F t := by
  let e : Equiv.Perm (Idx n) := Equiv.swap (0 : Idx n) i
  have he : e 0 = i := by simp [e]
  have hp := gas_permute e
  calc
    (∫ x, capTerm F t i x ∂πN n) =
        ∫ x, capTerm F t 0 (x ∘ e) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hg.2.1 e] with x hx
      simp only [capTerm, Function.comp_apply, he, hx]
    _ = ∫ x, capTerm F t 0 x ∂(πN n).map (fun v : Gas n => v ∘ e) := by
      exact (integral_map hp.measurable.aemeasurable
        (capTerm_measurable hg.1.meas t 0).aestronglyMeasurable).symm
    _ = ∫ x, capTerm F t 0 x ∂πN n := by
      rw [hp.map_eq]
    _ = tail F t := by
      have hs : MeasurableSet {x : Gas n | t < ‖x 0‖ ^ 2} :=
        measurableSet_lt measurable_const (cap_sq_measurable (n := n) 0)
      unfold tail
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : t < ‖x 0‖ ^ 2 <;> simp [capTerm, Set.indicator, hx]

private lemma capTerm_sum {n : ℕ} {F : Field n} (hg : Good F)
    (t : ℝ) (s : Finset (Idx n)) :
    Integrable (fun x => ∑ i ∈ s, capTerm F t i x) (πN n) ∧
      (∫ x, ∑ i ∈ s, capTerm F t i x ∂πN n) = ∑ _i ∈ s, tail F t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hint := capTerm_integrable hg.1 t i
      refine ⟨hint.add ih.1, ?_⟩
      rw [integral_add hint ih.1, capTerm_integral hg t i, ih.2]

private lemma cap_sum_lower {n : ℕ} {F : Field n} {L : ℝ} {x : Gas n}
    (hL : 0 < L) (hx : x ∈ bad n L) (hf : 0 ≤ F x) :
    3 / 2 * Count n * F x ≤ ∑ i, capTerm F (L / 7) i x := by
  change 3 / 2 * Count n <
    ∑ i, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0 at hx
  refine le_trans (mul_le_mul_of_nonneg_right hx.le hf) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : L < ‖x i‖ ^ 2
  · have hj : L / 7 < ‖x i‖ ^ 2 := by linarith
    simp [capTerm, hi, hj]
  · rw [if_neg hi, zero_mul]
    exact capTerm_nonneg hf (L / 7) i

private lemma cap_pointwise {n : ℕ} {F : Field n} {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (x : Gas n)
    (hf : 0 ≤ F x) (hc : F x ≤ exp (K * Count n)) :
    (bad n L).indicator (fun y => F y * max (log (F y)) 0) x ≤
      (2 / 3) * K * (∑ i, capTerm F (L / 7) i x) := by
  have hcoef : 0 ≤ (2 / 3 : ℝ) * K := by positivity
  by_cases hx : x ∈ bad n L
  · rw [Set.indicator_of_mem hx]
    have hcount : 0 ≤ Count n := by
      unfold Count
      positivity
    have hlog : max (log (F x)) 0 ≤ K * Count n := by
      refine max_le ?_ (mul_nonneg hK hcount)
      rcases eq_or_lt_of_le hf with hz | hp
      · rw [← hz, Real.log_zero]
        exact mul_nonneg hK hcount
      · simpa only [Real.log_exp] using Real.log_le_log hp hc
    calc
      F x * max (log (F x)) 0 ≤ F x * (K * Count n) :=
        mul_le_mul_of_nonneg_left hlog hf
      _ = (2 / 3) * K * (3 / 2 * Count n * F x) := by ring
      _ ≤ (2 / 3) * K * (∑ i, capTerm F (L / 7) i x) :=
        mul_le_mul_of_nonneg_left (cap_sum_lower hL hx hf) hcoef
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg hcoef
      (Finset.sum_nonneg fun i _ => capTerm_nonneg hf (L / 7) i)

theorem bad_capped {n : ℕ} {F : Field n} {K L : ℝ}
    (hg : Good F) (hK : 0 ≤ K) (hcap : Capped (πN n) F K) (hL : 0 < L) :
    badEntropy F L ≤ (2/3) * K * tail F (L/7) := by
  have hcount : 0 < Count n := by
    unfold Count
    positivity
  have hsum := capTerm_sum hg (L / 7) Finset.univ
  have hval : (∫ x, ∑ i, capTerm F (L / 7) i x ∂πN n) =
      Count n * tail F (L / 7) := by
    rw [hsum.2]
    simp [Finset.sum_const, nsmul_eq_mul, Idx, Count]
  have hright : Integrable
      (fun x => (2 / 3) * K * (∑ i, capTerm F (L / 7) i x)) (πN n) :=
    hsum.1.const_mul _
  unfold badEntropy
  apply (div_le_iff₀ hcount).2
  rw [← integral_indicator (cap_bad_measurable n L)]
  calc
    _ ≤ ∫ x, (2 / 3) * K * (∑ i, capTerm F (L / 7) i x) ∂πN n := by
      refine integral_mono_of_nonneg ?_ hright ?_
      · filter_upwards [hg.1.nonneg] with x hf
        change 0 ≤ (bad n L).indicator (fun y => F y * max (log (F y)) 0) x
        by_cases hx : x ∈ bad n L
        · rw [Set.indicator_of_mem hx]
          exact mul_nonneg hf (le_max_right _ _)
        · simp [hx]
      · filter_upwards [hg.1.nonneg, hcap] with x hf hc
        exact cap_pointwise hK hL x hf hc
    _ = (2 / 3) * K * tail F (L / 7) * Count n := by
      rw [integral_const_mul, hval]
      ring

end Landau
