-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Povzner
public import Landau.ShiftExtension
public import Landau.ShiftMoment
public import Landau.Moments
public import Landau.Conservation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma linear_radial_continuous {n : ℕ} {φ : ℝ → ℝ}
    (hc : Continuous φ) : Continuous (radial (n := n) φ) := by
  unfold radial
  fun_prop

private lemma linear_radial_transfer {n : ℕ} {γ A : ℝ} {S : Flow n}
    (hs : Canonical γ S) (hl : radialLimit γ S) (hA : 0 ≤ A)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ φ r)
    (hb : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ shell n, drift γ ε φ x ≤ A)
    {F : Field n} (hf : Good F) {t : ℝ} (ht : 0 ≤ t)
    (hft : Good (S t F)) :
    (∫ x : Gas n, φ (‖x 0‖ ^ 2) * S t F x ∂πN n) ≤
      (∫ x : Gas n, φ (‖x 0‖ ^ 2) * F x ∂πN n) + A * t ∧
    weighted (S t F) (radial φ) ≤
      weighted F (radial φ) + A * t * h (πN n) F := by
  have hw : MemLp (radial (n := n) φ) ⊤ (πN n) :=
    shell_bounded (linear_radial_continuous hc.continuous) ⊤
  have hn : (0 : Field n) ≤ᵐ[πN n] radial φ := by
    refine Eventually.of_forall fun x => ?_
    change 0 ≤ (∑ i : Idx n, φ (‖x i‖ ^ 2)) / Count n
    exact div_nonneg (Finset.sum_nonneg fun i _ => hp _ (sq_nonneg _))
      (by unfold Count; positivity)
  have hbound := radial_upper_pass (b := A) (c := 0) hl hc (by
    simpa only [zero_mul, sub_zero] using hb)
  have htest := drift_transfer S hs hA (le_refl (0 : ℝ))
    (hl φ hc).1 hw hn hbound hf ht hft
  rw [pairing_radial hft hc.continuous,
    pairing_radial hf hc.continuous] at htest
  simpa [actionBound] using htest

private lemma linear_norm_power (v : V) (k : ℝ) :
    (‖v‖ ^ (2 : ℕ)) ^ k = ‖v‖ ^ (2 * k) := by
  rw [Real.rpow_mul (norm_nonneg v), Real.rpow_two]

private lemma linear_weighted_power {n : ℕ} {F : Field n} (hf : Good F)
    {k : ℝ} (hc : Continuous (fun r : ℝ => r ^ k)) :
    weighted F (powerWeight k) =
      h (πN n) F + weighted F (radial (fun r => r ^ k)) := by
  have heq : powerWeight (n := n) k =
      fun x : Gas n => 1 + radial (fun r => r ^ k) x := by
    funext x
    simp only [powerWeight, radial, linear_norm_power]
  have heta := eta_data hf.1 hf.2.2
  have hw : MemLp (radial (n := n) (fun r => r ^ k)) ⊤ (πN n) :=
    shell_bounded (linear_radial_continuous hc) ⊤
  have hi : Integrable
      (fun x => eta (F x) * radial (fun r => r ^ k) x) (πN n) := by
    exact (memLp_one_iff_integrable.mpr heta.1).integrable_mul hw
  rw [heq]
  unfold weighted h
  simp only [mul_add, mul_one]
  rw [integral_add heta.1 hi, heta.2.2, add_div]

private lemma linear_two_power (k : ℝ) :
    (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
  calc
    (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by
      rw [sub_add_cancel]
    _ = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]

theorem moderate_moments {γ k : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) (hk : 1 < k)
    (hl : SemigroupResult γ) : ModerateMoment γ k := by
  obtain ⟨A, hA, hdrift⟩ := power_drift hk hγ hg
  refine ⟨2 * A, by positivity, ?_⟩
  intro m hm F hev hf t ht
  have hm1 : 1 ≤ m := by omega
  have hft := hl.1.symm hm1 F hev hf t ht
  have hh : 0 ≤ h (πN m) (F 0) :=
    (hl.1.entropyLaw hm1 F hev hf.1 hf.2.2).nonneg 0 le_rfl
  obtain ⟨S, hs, hS⟩ := hev
  have hlim := (hl.2 m hm1).2.2 S hs
  rw [hS t ht] at hft ⊢
  have hAt : A * t ≤ 2 * A * t :=
    mul_le_mul_of_nonneg_right (by linarith only [hA]) ht
  obtain ⟨φ, hc, hφ⟩ := shifted_smooth hk
  have he : ∀ r : ℝ, 0 ≤ r → φ r = (1 + r) ^ k :=
    fun r hr => (hφ r hr).1
  have hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ φ r := by
    intro r hr
    rw [he r hr]
    exact Real.rpow_nonneg (by positivity) _
  have hb := hdrift φ 1 zero_le_one le_rfl
    (fun r hr => (hφ r hr).2) m hm
  obtain ⟨hpair, hw⟩ :=
    linear_radial_transfer hs hlim hA.le hc hp hb hf ht hft
  have hsq : ∀ v : V, φ (‖v‖ ^ 2) = (1 + ‖v‖ ^ 2) ^ k :=
    fun v => he _ (sq_nonneg _)
  have hshift : shifted (S t (F 0)) k ≤ shifted (F 0) k + A * t := by
    simpa only [shifted, hsq] using hpair
  have hshift' : shifted (S t (F 0)) k ≤ shifted (F 0) k + 2 * A * t :=
    hshift.trans (add_le_add le_rfl hAt)
  refine ⟨hshift', ?_, ?_, ?_⟩
  · rw [linear_two_power k]
    calc
      weighted (S t (F 0)) (powerWeight k)
          ≤ 2 * weighted (S t (F 0)) (radial φ) :=
        (shifted_weight hk he hft).1
      _ ≤ 2 * ((2 : ℝ) ^ (k - 1) * weighted (F 0) (powerWeight k) +
          A * t * h (πN m) (F 0)) := by
        exact mul_le_mul_of_nonneg_left
          (hw.trans (add_le_add (shifted_weight hk he hf).2 le_rfl))
          (by norm_num)
      _ = _ := by ring
  · exact (moment_sandwich hk hft.1).1.trans
      (hshift'.trans (add_le_add (moment_sandwich hk hf.1).2 le_rfl))
  · intro hk2
    obtain ⟨hc0, hd0⟩ := unshifted_smooth hk2
    have hb0 := hdrift (fun r => r ^ k) 0 le_rfl zero_le_one
      (by
        intro r hr
        simpa only [zero_add] using hd0 r hr) m hm
    obtain ⟨hpair0, hw0⟩ :=
      linear_radial_transfer hs hlim hA.le hc0
        (fun r hr => Real.rpow_nonneg hr k) hb0 hf ht hft
    have hraw : moment (πN m) (S t (F 0)) k ≤
        moment (πN m) (F 0) k + A * t := by
      simpa only [moment, linear_norm_power] using hpair0
    refine ⟨hraw.trans (add_le_add le_rfl hAt), ?_⟩
    have hdec := (propagated_finite hs hf.1 hf.2.2 ht).2
    rw [linear_weighted_power hft hc0.continuous,
      linear_weighted_power hf hc0.continuous, add_assoc]
    exact add_le_add hdec
      (hw0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAt hh)))

end Landau
