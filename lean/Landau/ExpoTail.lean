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

theorem norm_exp_point {β a X : ℝ} (hb : 0 < β) (ha : 0 < a) (hx : 0 ≤ X) :
    X^2 ≤ tailFactor β a * exp ((a/2) * X^β) := by
  let y : ℝ := (a * β / 4) * X ^ β
  have hy : y ≤ exp (y - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (y - 1)
  have he : 0 < exp 1 := Real.exp_pos _
  have hc : 0 ≤ 4 / (a * β * exp 1) := by positivity
  have hbound : X ^ β ≤ 4 / (a * β * exp 1) * exp y := by
    calc
      X ^ β = 4 / (a * β * exp 1) * (y * exp 1) := by
        dsimp [y]
        field_simp <;> ring
      _ ≤ 4 / (a * β * exp 1) * (exp (y - 1) * exp 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy he.le) hc
      _ = 4 / (a * β * exp 1) * exp y := by
        rw [← Real.exp_add, sub_add_cancel]
  have hmul : y * (2 / β) = (a / 2) * X ^ β := by
    dsimp [y]
    field_simp <;> ring
  calc
    X ^ 2 = (X ^ β) ^ (2 / β) := by
      rw [← Real.rpow_mul hx,
        show β * (2 / β) = (2 : ℝ) by field_simp <;> ring,
        Real.rpow_two]
    _ ≤ (4 / (a * β * exp 1) * exp y) ^ (2 / β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hx _) hbound (by positivity)
    _ = (4 / (a * β * exp 1)) ^ (2 / β) * exp ((a / 2) * X ^ β) := by
      rw [Real.mul_rpow hc (Real.exp_pos y).le, ← Real.exp_mul, hmul]
    _ ≤ tailFactor β a * exp ((a / 2) * X ^ β) := by
      unfold tailFactor
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma sq_rpow_half {X : ℝ} (hx : 0 ≤ X) (β : ℝ) :
    (X ^ 2) ^ (β / 2) = X ^ β := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx,
    show (2 : ℝ) * (β / 2) = β by ring]

private lemma tailFactor_nonneg (β a : ℝ) : 0 ≤ tailFactor β a := by
  unfold tailFactor
  exact le_trans zero_le_one (le_max_left _ _)

private lemma exponential_tail_point {β a L X : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hL : 0 < L) (hx : 0 ≤ X)
    (ht : L / 7 < X ^ 2) :
    X ^ 2 ≤ tailFactor β a * exp (-(a / 2) * (L / 7) ^ (β / 2)) *
      exp (a * X ^ β) := by
  have hp : (L / 7) ^ (β / 2) ≤ X ^ β := by
    rw [← sq_rpow_half hx β]
    exact Real.rpow_le_rpow (by positivity) ht.le (by positivity)
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ a / 2 by positivity)
  refine (norm_exp_point hb ha hx).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (tailFactor_nonneg β a)
  apply Real.exp_le_exp.mpr
  linarith only [hm]

private lemma integrable_shell_weight {n : ℕ} {F : Field n}
    (hf : Density (πN n) F) {w : Field n} (hw : Measurable w) {B : ℝ}
    (hB : ∀ x : Gas n, ‖x 0‖ ^ 2 ≤ 3 * Count n → 0 ≤ w x ∧ w x ≤ B) :
    Integrable (fun x => w x * F x) (πN n) := by
  refine ((density_integrable hf).const_mul B).mono'
    (hw.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [gas_shell n, hf.nonneg] with x hx hFx
  have hs : ‖x 0‖ ^ 2 ≤ 3 * Count n := by
    rw [← hx.1]
    unfold energy
    exact Finset.single_le_sum (f := fun i : Idx n => ‖x i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Idx n))
  obtain ⟨hw0, hwB⟩ := hB x hs
  change ‖w x * F x‖ ≤ B * F x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 hFx)]
  exact mul_le_mul_of_nonneg_right hwB hFx

private lemma expMoment_integrable {n : ℕ} {F : Field n}
    (hf : Density (πN n) F) {β a : ℝ} (hb : 0 < β) (ha : 0 < a) :
    Integrable (fun x : Gas n => exp (a * ‖x 0‖ ^ β) * F x) (πN n) := by
  have hw : Measurable (fun x : Gas n => exp (a * ‖x 0‖ ^ β)) := by
    fun_prop
  refine integrable_shell_weight hf hw
    (B := exp (a * (3 * Count n) ^ (β / 2))) ?_
  intro x hx
  refine ⟨(Real.exp_pos _).le, ?_⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [← sq_rpow_half (norm_nonneg (x 0)) β]
  exact Real.rpow_le_rpow (sq_nonneg _) hx (by positivity)

theorem exponential_tail {n : ℕ} {F : Field n} (hf : Density (πN n) F)
    {β a L : ℝ} (hb : 0 < β) (ha : 0 < a) (hL : 0 < L) :
    tail F (L / 7) ≤ tailFactor β a * exp (-(a/2)*(L/7)^(β/2)) * expMoment F β a := by
  let s : Set (Gas n) := {v | L / 7 < ‖v 0‖ ^ 2}
  let C : ℝ := tailFactor β a * exp (-(a / 2) * (L / 7) ^ (β / 2))
  have hC : 0 ≤ C :=
    mul_nonneg (tailFactor_nonneg β a) (Real.exp_pos _).le
  have hw : Measurable (fun x : Gas n => ‖x 0‖ ^ 2) := by
    fun_prop
  have hs : MeasurableSet s := by
    unfold s
    exact measurableSet_lt measurable_const hw
  have hi : Integrable (fun x : Gas n => ‖x 0‖ ^ 2 * F x) (πN n) := by
    refine integrable_shell_weight hf hw (B := 3 * Count n) ?_
    intro x hx
    exact ⟨sq_nonneg _, hx⟩
  have hj := expMoment_integrable hf hb ha
  change (∫ x in s, ‖x 0‖ ^ 2 * F x ∂πN n) ≤
    C * ∫ x, exp (a * ‖x 0‖ ^ β) * F x ∂πN n
  rw [← integral_indicator hs, ← integral_const_mul]
  refine integral_mono_ae (hi.indicator hs) (hj.const_mul C) ?_
  filter_upwards [hf.nonneg] with x hFx
  change s.indicator (fun v : Gas n => ‖v 0‖ ^ 2 * F v) x ≤
    C * (exp (a * ‖x 0‖ ^ β) * F x)
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    change ‖x 0‖ ^ 2 * F x ≤ C * (exp (a * ‖x 0‖ ^ β) * F x)
    rw [← mul_assoc]
    have ht : L / 7 < ‖x 0‖ ^ 2 := hx
    exact mul_le_mul_of_nonneg_right
      (exponential_tail_point hb ha hL (norm_nonneg (x 0)) ht) hFx
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le hFx)

end Landau
