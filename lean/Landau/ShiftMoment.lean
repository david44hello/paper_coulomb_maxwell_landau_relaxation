-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NormalDensity
public import Landau.EtaBasic
public import Landau.MomentShift

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma shift_weight_bounds {k s : ℝ} (hk : 1 < k) (hs : 0 ≤ s) :
    1 + s ^ k ≤ 2 * (1 + s) ^ k ∧
    (1 + s) ^ k ≤ (2 : ℝ) ^ (k - 1) * (1 + s ^ k) := by
  have hk0 : 0 ≤ k := le_trans zero_le_one hk.le
  constructor
  · have h₁ : (1 : ℝ) ^ k ≤ (1 + s) ^ k :=
      Real.rpow_le_rpow zero_le_one (by linarith) hk0
    rw [Real.one_rpow] at h₁
    have h₂ : s ^ k ≤ (1 + s) ^ k :=
      Real.rpow_le_rpow hs (by linarith) hk0
    rw [two_mul]
    exact add_le_add h₁ h₂
  · have hmid := (convexOn_rpow hk.le).2
      (show (1 : ℝ) ∈ Ici (0 : ℝ) from zero_le_one)
      (show s ∈ Ici (0 : ℝ) from hs)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at hmid
    calc
      (1 + s) ^ k =
          (2 : ℝ) ^ k * (1 / 2 * 1 + 1 / 2 * s) ^ k := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : (0 : ℝ) ≤ 1 / 2 * 1 + 1 / 2 * s)]
        rw [show (2 : ℝ) * (1 / 2 * 1 + 1 / 2 * s) = 1 + s by ring]
      _ ≤ (2 : ℝ) ^ k * (1 / 2 * 1 + 1 / 2 * s ^ k) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (2 : ℝ) ^ (k - 1) * (1 + s ^ k) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring

private lemma shift_power_radial (n : ℕ) (k : ℝ) :
    powerWeight (n := n) k = radial (fun s => 1 + s ^ k) := by
  funext x
  have hc : 0 < Count n := by
    unfold Count
    positivity
  have hone : (∑ _i : Idx n, (1 : ℝ)) = Count n := by
    simp [Idx, Count]
  have hp (i : Idx n) : ‖x i‖ ^ (2 * k) = (‖x i‖ ^ 2) ^ k := by
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  unfold powerWeight radial
  simp only [hp, Finset.sum_add_distrib, hone, add_div, div_self hc.ne']

private lemma shift_radial_integrable {n : ℕ} {F : Field n} (hg : Good F)
    {g : ℝ → ℝ} (hc : Continuous g) :
    Integrable (fun x => eta (F x) * radial g x) (πN n) := by
  have hr : Continuous (radial (n := n) g) := by
    unfold radial
    fun_prop
  have hi := (eta_data hg.1 hg.2.2).1
  have hw : MemLp (radial (n := n) g) ⊤ (πN n) := shell_bounded hr ⊤
  exact (memLp_one_iff_integrable.mpr hi).integrable_mul hw

private lemma shift_weighted_radial_le {n : ℕ} {F : Field n} (hg : Good F)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    {c : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → a s ≤ c * b s) :
    weighted F (radial a) ≤ c * weighted F (radial b) := by
  have hn : 0 ≤ Count n := by
    unfold Count
    positivity
  have hnn := (eta_data hg.1 hg.2.2).2.1
  unfold weighted
  rw [← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ hn
  apply integral_mono_ae (shift_radial_integrable hg ha)
    ((shift_radial_integrable hg hb).const_mul c)
  filter_upwards [hnn] with x hx
  change 0 ≤ eta (F x) at hx
  change eta (F x) * radial a x ≤ c * (eta (F x) * radial b x)
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ hx
  unfold radial
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hn
  exact Finset.sum_le_sum fun i _ => hab _ (sq_nonneg (‖x i‖))

theorem shifted_weight {n : ℕ} {k : ℝ} (hk : 1 < k) {φ : ℝ → ℝ}
    (hφ : ∀ r : ℝ, 0 ≤ r → φ r = (1+r)^k) {F : Field n} (hg : Good F) :
    weighted F (powerWeight k) ≤ 2 * weighted F (radial φ) ∧
    weighted F (radial φ) ≤ 2^(k-1) * weighted F (powerWeight k) := by
  have hr : radial (n := n) φ = radial (fun s => (1 + s) ^ k) := by
    funext x
    unfold radial
    refine congrArg (fun z : ℝ => z / Count n) ?_
    exact Finset.sum_congr rfl fun i _ => hφ _ (sq_nonneg (‖x i‖))
  have hk0 : 0 ≤ k := le_trans zero_le_one hk.le
  have hp : Continuous (fun s : ℝ => s ^ k) :=
    continuous_id.rpow_const (fun _ => Or.inr hk0)
  have hadd : Continuous (fun s : ℝ => 1 + s) := by
    fun_prop
  have ha : Continuous (fun s : ℝ => 1 + s ^ k) := hadd.comp hp
  have hb : Continuous (fun s : ℝ => (1 + s) ^ k) := hp.comp hadd
  rw [shift_power_radial n k, hr]
  constructor
  · exact shift_weighted_radial_le hg ha hb
      (fun s hs => (shift_weight_bounds hk hs).1)
  · exact shift_weighted_radial_le hg hb ha
      (fun s hs => (shift_weight_bounds hk hs).2)

end Landau
