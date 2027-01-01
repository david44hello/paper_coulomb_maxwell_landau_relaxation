-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau
open scoped ContDiff

private def vectorCoords : V ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private theorem continuous_grad_coord {n : ℕ} {f : Field n}
    (hf : ContDiff ℝ ∞ f) (i : Idx n) :
    Continuous (fun x => grad f x i) := by
  have hd : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp)
  have hc : Continuous (fun x : Gas n => fun k : Fin 3 =>
      fderiv ℝ f x (Pi.single i (EuclideanSpace.single k 1))) := by
    apply continuous_pi
    intro k
    exact hd.clm_apply continuous_const
  exact vectorCoords.symm.continuous.comp hc

private theorem continuous_cross_gas {n : ℕ} {u v : Gas n → V}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => cross (u x) (v x)) := by
  have hu' (k : Fin 3) : Continuous (fun x => (u x).ofLp k) :=
    (continuous_apply k).comp (vectorCoords.continuous.comp hu)
  have hv' (k : Fin 3) : Continuous (fun x => (v x).ofLp k) :=
    (continuous_apply k).comp (vectorCoords.continuous.comp hv)
  have hc : Continuous (fun x => (u x).ofLp ⨯₃ (v x).ofLp) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
    · exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
    · exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))
  exact vectorCoords.symm.continuous.comp hc

private theorem measurable_rotation_sq {n : ℕ} {f : Field n}
    (hf : ContDiff ℝ ∞ f) (i j : Idx n) :
    Measurable (fun x => ENNReal.ofReal (‖rotation f i j x‖ ^ 2)) := by
  have hr : Continuous (rotation f i j) :=
    continuous_cross_gas
      (u := fun x : Gas n => x i - x j)
      (v := fun x => grad f x i - grad f x j)
      ((continuous_apply i).sub (continuous_apply j))
      ((continuous_grad_coord hf i).sub (continuous_grad_coord hf j))
  simpa only [pow_two, Pi.mul_apply] using
    (hr.norm.mul hr.norm).measurable.ennreal_ofReal

private theorem ofReal_pairSq_grad {n : ℕ} (f : Field n) (x : Gas n) :
    ENNReal.ofReal (pairSq x (grad f x)) =
      ENNReal.ofReal (1 / 2) *
        ∑ i, ∑ j, ENNReal.ofReal (‖rotation f i j x‖ ^ 2) := by
  change ENNReal.ofReal ((∑ i, ∑ j, ‖rotation f i j x‖ ^ 2) / 2) = _
  have hhalf (a : ℝ) : a / 2 = (1 / 2) * a := by ring
  rw [hhalf, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (1 / 2) * a)
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl ?_
    intro i _
    apply ENNReal.ofReal_sum_of_nonneg
    intro j _
    exact sq_nonneg _
  · intro i _
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem measurable_sum_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (g : ι → α → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

private theorem lintegral_ordered_half {n : ℕ}
    (g : Idx n → Idx n → Gas n → ℝ≥0∞)
    (hg : ∀ i j, Measurable (g i j)) :
    (∫⁻ x, ENNReal.ofReal (1 / 2) * (∑ i, ∑ j, g i j x) ∂πN n) =
      ENNReal.ofReal (1 / 2) *
        ∑ i, ∑ j, ∫⁻ x, g i j x ∂πN n := by
  have hrow (i : Idx n) : Measurable (fun x => ∑ j, g i j x) :=
    measurable_sum_aux Finset.univ (g i) (hg i)
  have hs : Measurable (fun x => ∑ i, ∑ j, g i j x) :=
    measurable_sum_aux Finset.univ (fun i x => ∑ j, g i j x) hrow
  rw [lintegral_const_mul _ hs]
  apply congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (1 / 2) * a)
  calc
    (∫⁻ x, ∑ i, ∑ j, g i j x ∂πN n) =
        ∑ i, ∫⁻ x, ∑ j, g i j x ∂πN n := by
      apply lintegral_finsetSum
      exact fun i _ => hrow i
    _ = ∑ i, ∑ j, ∫⁻ x, g i j x ∂πN n := by
      refine Finset.sum_congr rfl ?_
      intro i _
      apply lintegral_finsetSum
      exact fun j _ => hg i j

private theorem integral_pairSq_grad {n : ℕ} {f : Field n}
    (hf : ContDiff ℝ ∞ f) :
    (∫⁻ x, ENNReal.ofReal (pairSq x (grad f x)) ∂πN n) =
      ENNReal.ofReal (1 / 2) *
        ∑ i, ∑ j, ∫⁻ x, ENNReal.ofReal (‖rotation f i j x‖ ^ 2) ∂πN n := by
  simp_rw [ofReal_pairSq_grad]
  exact lintegral_ordered_half
    (fun i j x => ENNReal.ofReal (‖rotation f i j x‖ ^ 2))
    (measurable_rotation_sq hf)

private theorem ordered_coefficient (n : ℕ) :
    ENNReal.ofReal (4 / Count n) *
      ENNReal.ofReal (1 / (Count n - 1)) *
      ENNReal.ofReal (1 / 2) =
    ENNReal.ofReal (2 / (Count n * (Count n - 1))) := by
  have hc : 0 < Count n := by
    unfold Count
    positivity
  have hd : 0 < Count n - 1 := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    unfold Count
    push_cast
    linarith
  have ha : 0 ≤ 4 / Count n := by positivity
  have hb : 0 ≤ 4 / Count n * (1 / (Count n - 1)) := by positivity
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  apply congrArg ENNReal.ofReal
  field_simp <;> ring

theorem energy_ordered {n : ℕ} {f : Field n} (hf : ContDiff ℝ ∞ f) :
    cost 0 (rotation f) = smoothD f := by
  unfold cost smoothD smoothEnergy
  simp only [pairWeight, zero_div, ENNReal.rpow_zero, one_mul]
  rw [integral_pairSq_grad hf, ← mul_assoc, ← mul_assoc,
    ordered_coefficient]

end Landau
