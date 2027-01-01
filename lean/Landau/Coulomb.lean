-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.WeightLower
public import Landau.MasterReal
public import Landau.PowProp
public import Landau.MomentShift

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma soft_power_bounds {p C K M E : ℝ}
    (hp : 0 < p) (hC : 0 < C) (hM : 1 ≤ M)
    (hE : 0 ≤ E) (hEK : E ≤ K) :
    0 < (1+p+C)*(1+K)*(M+E+1) ∧
    E ≤ (1+p+C)*(1+K)*(M+E+1) ∧
    ∀ t : ℝ, 0 ≤ t →
      (1+K) * (p*(1+M) + C*(1+E)*t) ≤
        (1+p+C)*(1+K)*(M+E+1)*(1+t) := by
  have hK : 0 ≤ K := hE.trans hEK
  have hX : 0 < M+E+1 := by linarith
  have hA : 0 < 1+p+C := by positivity
  have hK1 : 0 < 1+K := by positivity
  refine ⟨mul_pos (mul_pos hA hK1) hX, ?_, ?_⟩
  · calc
      E ≤ 1 * (1+K) * 1 := by linarith
      _ ≤ (1+p+C)*(1+K)*(M+E+1) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (by linarith) hK1.le)
          (by linarith) zero_le_one (mul_pos hA hK1).le
  · intro t ht
    have h₁ : p*(1+M) ≤ (1+p+C)*(M+E+1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hA.le
    have h₂ : C*(1+E) ≤ (1+p+C)*(M+E+1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hA.le
    calc
      (1+K) * (p*(1+M) + C*(1+E)*t) ≤
          (1+K) * ((1+p+C)*(M+E+1) + (1+p+C)*(M+E+1)*t) :=
        mul_le_mul_of_nonneg_left
          (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ ht)) hK1.le
      _ = (1+p+C)*(1+K)*(M+E+1)*(1+t) := by ring

private lemma soft_power_two (k : ℝ) :
    (2 : ℝ) * 2 ^ (k-1) = 2 ^ k := by
  have he := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 : ℝ) (k-1)
  rw [show (1 : ℝ) + (k-1) = k by ring, Real.rpow_one] at he
  exact he.symm

/-- Theorem 5.5, conditional on the named steps from Sections 3 and 4. -/
theorem soft_power_of_moment {γ k : ℝ} (hγ : γ < -2) (hk : 1 + |γ| / 2 < k)
    (hs : StaticN γ) (hl : EvolutionLaw γ) (hm : VerySoftMoment γ k) :
    SoftPower γ k ((2*k-2-|γ|)/|γ|) := by
  have hk1 : 1 < k := by linarith [abs_nonneg γ]
  have hg : 0 < |γ| := abs_pos.mpr (by linarith)
  have hkm : 0 < k-1 := sub_pos.mpr hk1
  have hden : 0 < 2*(k-1) := by positivity
  let δ : ℝ := |γ| / (2*(k-1))
  have hd : 0 < δ := div_pos hg hden
  have hd1 : δ < 1 := (div_lt_one hden).2 (by linarith)
  have hrate : (1-δ)/δ = (2*k-2-|γ|)/|γ| := by
    dsimp [δ]
    field_simp [hg.ne', hkm.ne'] <;> ring
  obtain ⟨_, _, _, _, _, hpoly, _⟩ := hs
  obtain ⟨c, hc, hstatic⟩ := hpoly k hk1
  obtain ⟨C, hC, hgrowth⟩ := hm
  obtain ⟨A, hA, hprop⟩ := power_propagate hc hd hd1
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  refine ⟨A * (1 + (2 : ℝ)^k + C), by positivity, ?_⟩
  intro m hm4 F hev hf hsym K hK hcap t ht
  letI : IsProbabilityMeasure (πN m) := gas_probability m
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hfin : FiniteH (πN m) (F 0) :=
    finite_of_bdd hf ⟨exp (K * Count m), hcap⟩
  have hgood0 : Good (F 0) := ⟨hf, hsym, hfin⟩
  have hgood := hl.symm hm1 F hev hgood0
  have hcapped := hl.cap hm1 F hev hf K hcap
  have hbal := hl.entropyLaw hm1 F hev hf hfin
  have hinit : 0 ≤ h (πN m) (F 0) := by
    unfold h
    exact div_nonneg (H_nonneg hf) (by unfold Count; positivity)
  have hinitK : h (πN m) (F 0) ≤ K := entropy_cap hf hcap
  have hM0 : 1 ≤ moment (πN m) (F 0) k := (power_lower hgood0 hk1).1
  let B : ℝ := (1 + (2 : ℝ)^k + C) * (1+K) *
    (moment (πN m) (F 0) k + h (πN m) (F 0) + 1)
  obtain ⟨hB, hB0, hBt⟩ := soft_power_bounds hp hC hM0 hinit hinitK
  have hM : ∀ s : ℝ, 0 ≤ s →
      0 < (1+K) * moment (πN m) (F s) k ∧
      (1+K) * moment (πN m) (F s) k ≤ B * (1+s) := by
    intro s hs
    have hgs := hgood s hs
    have hMs : 1 ≤ moment (πN m) (F s) k := (power_lower hgs hk1).1
    refine ⟨mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hMs), ?_⟩
    apply le_trans _ (hBt s hs)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      moment (πN m) (F s) k ≤ shifted (F s) k :=
        (moment_sandwich hk1 hgs.1).1
      _ ≤ 2 * shifted (F 0) k + C * (1 + h (πN m) (F 0)) * s :=
        hgrowth m hm2 F hev hgood0 s hs
      _ ≤ 2 * (2 ^ (k-1) * (1 + moment (πN m) (F 0) k)) +
          C * (1 + h (πN m) (F 0)) * s :=
        add_le_add
          (mul_le_mul_of_nonneg_left (moment_sandwich hk1 hf).2 (by norm_num))
          le_rfl
      _ = 2 ^ k * (1 + moment (πN m) (F 0) k) +
          C * (1 + h (πN m) (F 0)) * s := by
        rw [← mul_assoc, soft_power_two k]
  have hlow : ∀ s : ℝ, 0 ≤ s →
      ENNReal.ofReal
        (c * h (πN m) (F s) ^ (1+δ) /
          ((1+K) * moment (πN m) (F s) k) ^ δ) ≤
        production γ (F s) := by
    intro s hs
    apply cost_test
    intro d hd'
    exact (hstatic m hm4 (F s) (hgood s hs) d hd').1 K hK (hcapped s hs)
  have hdec := hprop
    (fun s => h (πN m) (F s))
    (fun s => (1+K) * moment (πN m) (F s) k)
    (fun s => production γ (F s))
    B hbal hB hB0 hM hlow t ht
  rw [hrate] at hdec
  calc
    h (πN m) (F t) ≤ A * B * (1+t)^(-((2*k-2-|γ|)/|γ|)) := hdec
    _ = A * (1 + (2 : ℝ)^k + C) * (1+K) *
        (moment (πN m) (F 0) k + h (πN m) (F 0) + 1) *
        (1+t)^(-((2*k-2-|γ|)/|γ|)) := by
      unfold B
      ring

end Landau
