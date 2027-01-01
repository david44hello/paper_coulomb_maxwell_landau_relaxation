-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketTail
public import Landau.PeelDerivative
public import Landau.PeelLaw
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma ticket_tail_measurable (L : ℝ) (S : Finset (Idx n)) :
    Measurable (hotTail L S) := by
  unfold hotTail
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hc : Continuous (fun x : Gas n => ‖x i‖ ^ 2) := by
      fun_prop
    have ht : Measurable (fun x : Gas n =>
        if L / 7 < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) := by
      exact Measurable.ite (measurableSet_lt measurable_const hc.measurable)
        hc.measurable measurable_const
    exact ht.add ih

private lemma ticket_tail_bounds (L : ℝ) (S : Finset (Idx n)) (x : Gas n) :
    0 ≤ hotTail L S x ∧ hotTail L S x ≤ energy x := by
  unfold hotTail energy
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split
    · exact sq_nonneg _
    · exact le_rfl
  · calc
      _ ≤ ∑ i ∈ S, ‖x i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact le_rfl
        · exact sq_nonneg _
      _ ≤ ∑ i, ‖x i‖ ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => sq_nonneg _)

private lemma ticket_variance_le (a : Data A) :
    21 * variance 5 a ≤ 3 * Count n - observed a := by
  calc
    21 * variance 5 a = 3 * Count n - used 5 a := by
      rw [variance, show Count 5 = 7 by norm_num [Count]]
      ring
    _ ≤ 3 * Count n - observed a := by
      exact sub_le_sub le_rfl (observed_le 5 a)

theorem ticket_extent (r : Frame A 5) (a : Data A) (hu : Continuous u)
    (he : 6 ≤ 21 * variance 5 a) (hl : L < 3 * Count n - observed a) :
    21 * variance 5 a * (∫ y, u (fill r a y) ^ 2 ∂πN 5) ≤
      7 * avg r (fun x => hotTail L Aᶜ x * u x ^ 2) a := by
  have hv : 0 < variance 5 a := by
    linarith only [he]
  have hfill : Continuous (fill r a) := (r.fill_smooth a).continuous
  have hsq : Continuous (fun y : Gas 5 => u (fill r a y) ^ 2) := by
    simp only [sq]
    exact (hu.comp hfill).mul (hu.comp hfill)
  have henergy : Continuous (fun x : Gas n => energy x) := by
    unfold energy
    fun_prop
  have hsq_int : Integrable (fun y => u (fill r a y) ^ 2) (πN 5) :=
    memLp_one_iff_integrable.mp (shell_bounded hsq 1)
  have hprod : Integrable
      (fun y => energy (fill r a y) * u (fill r a y) ^ 2) (πN 5) :=
    memLp_one_iff_integrable.mp
      (shell_bounded ((henergy.comp hfill).mul hsq) 1)
  have htail_int : Integrable
      (fun y => hotTail L Aᶜ (fill r a y) * u (fill r a y) ^ 2) (πN 5) := by
    have hm : Measurable
        (fun y => hotTail L Aᶜ (fill r a y) * u (fill r a y) ^ 2) :=
      ((ticket_tail_measurable L Aᶜ).comp (r.fill_meas a)).mul hsq.measurable
    refine hprod.mono' hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨h0, hle⟩ := ticket_tail_bounds L Aᶜ (fill r a y)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h0 (sq_nonneg (u (fill r a y))))]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  unfold avg
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (hsq_int.const_mul (21 * variance 5 a))
    (htail_int.const_mul 7) ?_
  filter_upwards [gas_shell 5] with y hy
  have hpoint := (ticket_variance_le a).trans
    (hot_tail r a (y := y) hy hv hl)
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_right hpoint (sq_nonneg (u (fill r a y))))

end Peel

end Landau
