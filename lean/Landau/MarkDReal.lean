-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth
public import Landau.FluxMeas
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma markd_pair_nonneg {n : ℕ} (γ : ℝ) (g : Flux n)
    (i j : Idx n) (x : Gas n) :
    0 ≤ pairCharge γ g x i j := by
  unfold pairCharge
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

private lemma markd_pair_integrable {n : ℕ} (γ : ℝ) {u : Field n}
    (hu : ContDiff ℝ ∞ u) (i j : Idx n) :
    Integrable (fun x => pairCharge γ (rotation u) x i j) (πN n) := by
  have hb : Continuous (fun x : Gas n => ‖x i - x j‖ ^ 2 + 1) := by
    fun_prop
  have hw : Continuous
      (fun x : Gas n => (‖x i - x j‖ ^ 2 + 1) ^ (γ / 2)) := by
    refine hb.rpow_const ?_
    intro x
    left
    exact ne_of_gt (by positivity)
  have hg : Continuous (fun x : Gas n => ‖rotation u i j x‖ ^ 2) := by
    have hr := rotation_cont hu i j
    fun_prop
  unfold pairCharge
  exact memLp_one_iff_integrable.mp (shell_bounded (hw.mul hg) 1)

private lemma markd_sum_integral {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (h0 : ∀ i x, 0 ≤ f i x) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
    ENNReal.ofReal (∫ x, ∑ i ∈ s, f i x ∂μ) =
      ∑ i ∈ s, ENNReal.ofReal (∫ x, f i x ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi0 : 0 ≤ ∫ x, f i x ∂μ :=
      integral_nonneg (h0 i)
    have hs0 : 0 ≤ ∫ x, ∑ j ∈ s, f j x ∂μ :=
      integral_nonneg fun x => Finset.sum_nonneg fun j _ => h0 j x
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (hf i) ih.1, ENNReal.ofReal_add hi0 hs0, ih.2]

private lemma markd_pair_integral {n : ℕ} (γ : ℝ) {u : Field n}
    (hu : ContDiff ℝ ∞ u) (i j : Idx n) :
    ENNReal.ofReal (∫ x, pairCharge γ (rotation u) x i j ∂πN n) =
      ∫⁻ x, (ENNReal.ofReal (‖x i - x j‖ ^ 2 + 1)) ^ (γ / 2) *
        ENNReal.ofReal (‖rotation u i j x‖ ^ 2) ∂πN n := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (markd_pair_integrable γ hu i j)
    (Filter.Eventually.of_forall (markd_pair_nonneg γ (rotation u) i j))]
  apply lintegral_congr_ae
  filter_upwards with x
  have hb : 0 < ‖x i - x j‖ ^ 2 + 1 := by positivity
  unfold pairCharge
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hb.le (γ / 2)),
    ENNReal.ofReal_rpow_of_pos hb]

private lemma markd_full_integral {n : ℕ} (γ : ℝ) {u : Field n}
    (hu : ContDiff ℝ ∞ u) :
    ENNReal.ofReal (∫ x, fullCharge γ (rotation u) x ∂πN n) =
      ∑ i, ∑ j, ∫⁻ x, (ENNReal.ofReal (‖x i - x j‖ ^ 2 + 1)) ^ (γ / 2) *
        ENNReal.ofReal (‖rotation u i j x‖ ^ 2) ∂πN n := by
  have hrow (i : Idx n) :=
    markd_sum_integral (μ := πN n) Finset.univ
      (fun j x => pairCharge γ (rotation u) x i j)
      (markd_pair_integrable γ hu i)
      (markd_pair_nonneg γ (rotation u) i)
  have hrow0 (i : Idx n) (x : Gas n) :
      0 ≤ ∑ j, pairCharge γ (rotation u) x i j :=
    Finset.sum_nonneg fun j _ => markd_pair_nonneg γ (rotation u) i j x
  have hall :=
    markd_sum_integral (μ := πN n) Finset.univ
      (fun i x => ∑ j, pairCharge γ (rotation u) x i j)
      (fun i => (hrow i).1) hrow0
  unfold fullCharge
  rw [hall.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hrow i).2]
  exact Finset.sum_congr rfl fun j _ => markd_pair_integral γ hu i j

private lemma markd_coefficient (n : ℕ) :
    1 / Count n ≤ Count n * (2 / (Count n * (Count n - 1))) := by
  have htwo : (2 : ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hn : 0 < Count n := by linarith
  have hm : 0 < Count n - 1 := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ hn (mul_pos hn hm)]
  nlinarith [sq_nonneg (Count n)]

theorem markd_real {n : ℕ} (γ : ℝ) {u : Field n} (hu : ContDiff ℝ ∞ u) :
    0 ≤ markD γ (rotation u) ∧
    ENNReal.ofReal (markD γ (rotation u)) ≤ ENNReal.ofReal (Count n) * regularCost γ 1 (rotation u) := by
  have hn : 0 < Count n := by
    unfold Count
    positivity
  have hfull : 0 ≤ ∫ x, fullCharge γ (rotation u) x ∂πN n := by
    apply integral_nonneg
    intro x
    unfold fullCharge
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => markd_pair_nonneg γ (rotation u) i j x
  constructor
  · exact div_nonneg hfull hn.le
  · have hdiv (a b : ℝ) : a / b = (1 / b) * a := by ring
    have hinv : 0 ≤ 1 / Count n := by positivity
    unfold markD regularCost
    rw [hdiv, ENNReal.ofReal_mul hinv, markd_full_integral γ hu,
      ← mul_assoc, ← ENNReal.ofReal_mul hn.le]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (markd_coefficient n)) bot_le

end Landau
