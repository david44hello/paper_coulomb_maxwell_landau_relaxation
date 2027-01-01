-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

private lemma restore_count_pos (n : ℕ) : 0 < Count n := by
  unfold Count
  positivity

open MeasureTheory.Measure in
private lemma distinct_flat (n : ℕ) :
    ∀ᵐ x ∂flatVol n, x 0 ≠ x 1 := by
  let D : Set (Gas n) := {x | x 0 = x 1}
  have hD : MeasurableSet D := by
    exact (isClosed_eq
      (by fun_prop : Continuous (fun x : Gas n => x 0))
      (by fun_prop : Continuous (fun x : Gas n => x 1))).measurableSet
  have h10 : (1 : Idx n) ≠ 0 := by
    intro h
    have he : 1 % (n + 2) = (0 : ℕ) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  let s : V → Gas n := fun y i => if i = 0 then y else 0
  have hs : Continuous s := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [s, if_pos hi]
      exact continuous_id
    · simp only [s, if_neg hi]
      exact continuous_const
  let B : Set (V × Gas n) :=
    (fun p : V × Gas n => s p.1 + p.2) ⁻¹' D
  have hB : MeasurableSet B := by
    apply hD.preimage
    exact ((hs.comp continuous_fst).add continuous_snd).measurable
  have hzero :
      ((volume : Measure V).prod (volume : Measure (Gas n))) B = 0 := by
    rw [Measure.prod_apply_symm hB]
    calc
      _ = ∫⁻ _x : Gas n, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        refine Eventually.of_forall fun x => ?_
        refine measure_mono_null ?_ (measure_singleton (x 1 - x 0))
        intro y hy
        change (s y + x) 0 = (s y + x) 1 at hy
        change y = x 1 - x 0
        rw [eq_sub_iff_add_eq]
        simpa [s, h10] using hy
      _ = 0 := by simp
  rw [Measure.prod_apply hB] at hzero
  have hconst : (∫⁻ _y : V, volume D) = 0 := by
    refine Eq.trans ?_ hzero
    apply lintegral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change volume D = volume ((fun x : Gas n => s y + x) ⁻¹' D)
    have ht : MeasurePreserving (fun x : Gas n => s y + x) volume volume := by
      apply measurePreserving_add_left
    rw [← Measure.map_apply ht.measurable hD, ht.map_eq]
  rw [lintegral_const] at hconst
  have hu : (volume : Measure V) Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'
  have hd : (volume : Measure (Gas n)) D = 0 :=
    (mul_eq_zero.mp hconst).resolve_right hu
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact hd

private lemma restore_center_pos (x : Gas n) (hx : x 0 ≠ x 1) :
    0 < energy (center x) := by
  have h : ∃ i, center x i ≠ 0 := by
    by_contra! he
    have h0 := he 0
    have h1 := he 1
    simp only [center, sub_eq_zero] at h0 h1
    exact hx (h0.trans h1.symm)
  obtain ⟨i, hi⟩ := h
  unfold energy
  refine Finset.sum_pos' (fun j _ => sq_nonneg _) ?_
  exact ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

private lemma restore_center_sum (x : Gas n) :
    (∑ i, center x i) = 0 := by
  have hc : Count n ≠ 0 := (restore_count_pos n).ne'
  have hcard : (Finset.univ : Finset (Idx n)).card = n + 2 := by
    simp [Idx]
  unfold center
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  change (∑ i, x i) - (Count n * (Count n)⁻¹) • (∑ i, x i) = 0
  rw [mul_inv_cancel₀ hc, one_smul, sub_self]

private lemma restore_radial_shell (x : Gas n) (hx : 0 < energy (center x)) :
    gasRadial x ∈ shell n := by
  have hc : 0 < 3 * Count n := mul_pos (by norm_num) (restore_count_pos n)
  constructor
  · change (∑ i, ‖(√(3 * Count n) / √(energy (center x))) • center x i‖ ^ 2) =
      3 * Count n
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    change (√(3 * Count n) / √(energy (center x))) ^ 2 * energy (center x) =
      3 * Count n
    rw [div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hx.le,
      div_mul_cancel₀ _ hx.ne']
  · unfold gasRadial
    rw [← Finset.smul_sum, restore_center_sum, smul_zero]

private lemma restore_affine (x : Gas n) (hx : 0 < energy (center x)) :
    affineTest (sampleStats x) (gasRadial x) = x := by
  have hc : 0 < 3 * Count n := mul_pos (by norm_num) (restore_count_pos n)
  have hscale :
      √(energy (center x) / (3 * Count n)) *
        (√(3 * Count n) / √(energy (center x))) = 1 := by
    rw [Real.sqrt_div hx.le, div_mul_div_comm,
      mul_comm (√(energy (center x)))]
    exact div_self (by positivity)
  funext i
  change ((Count n)⁻¹ • ∑ j, x j) +
    √(energy (center x) / (3 * Count n)) •
      ((√(3 * Count n) / √(energy (center x))) • center x i) = x i
  rw [smul_smul, hscale, one_smul]
  unfold center
  rw [add_comm, sub_add_cancel]

theorem restore (n : ℕ) : ∀ᵐ x ∂flatVol n,
    0 < (sampleStats x).2 ∧ gasRadial x ∈ shell n ∧ affineTest (sampleStats x) (gasRadial x) = x := by
  filter_upwards [distinct_flat n] with x hx
  have he := restore_center_pos x hx
  refine ⟨?_, restore_radial_shell x he, restore_affine x he⟩
  change 0 < energy (center x) / (3 * Count n)
  exact div_pos he (mul_pos (by norm_num) (restore_count_pos n))

end Isotropic

end Landau
