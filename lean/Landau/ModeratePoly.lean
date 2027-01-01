-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.WeightLower
public import Landau.MasterReal
public import Landau.PowProp

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma moderate_linear_bound {a C U s x y : ℝ}
    (ha : a ≤ U) (hc : 0 ≤ C) (hcu : C ≤ U)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : y ≤ x) :
    a * x + C * s * y ≤ U * x * (1 + s) := by
  calc
    a * x + C * s * y ≤ a * x + C * s * x :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (mul_nonneg hc hs))
    _ ≤ U * x + U * s * x :=
      add_le_add (mul_le_mul_of_nonneg_right ha hx)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcu hs) hx)
    _ = U * x * (1 + s) := by ring

private lemma moderate_exponent {g k : ℝ} (hg : 0 < g) (hk : 1 + g / 2 < k) :
    0 < g / (2 * (k - 1)) ∧
    g / (2 * (k - 1)) < 1 ∧
    (1 - g / (2 * (k - 1))) / (g / (2 * (k - 1))) =
      (2 * k - 2 - g) / g := by
  have hk0 : 0 < k - 1 := by linarith
  have hden : 0 < 2 * (k - 1) := by positivity
  refine ⟨div_pos hg hden, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp <;> ring

/-- Theorem 5.4(b), from the two moment bounds and the finite-particle static result. -/
theorem moderate_power_of_moment {γ k : ℝ} (hγ : γ < 0) (hk : 1 + |γ| / 2 < k)
    (hs : StaticN γ) (hl : EvolutionLaw γ) (hm : ModerateMoment γ k) :
    ModeratePower γ k := by
  have hg : 0 < |γ| := abs_pos.mpr hγ.ne
  have hk1 : 1 < k := by linarith
  let δ : ℝ := |γ| / (2 * (k - 1))
  have hd : 0 < δ := (moderate_exponent hg hk).1
  have hd1 : δ < 1 := (moderate_exponent hg hk).2.1
  have he : (1 - δ) / δ = (2 * k - 2 - |γ|) / |γ| :=
    (moderate_exponent hg hk).2.2
  obtain ⟨_, _, _, _, _, hpow, _⟩ := hs
  obtain ⟨c, hc, hstatic⟩ := hpow k hk1
  obtain ⟨A, hA, hprop⟩ := power_propagate hc hd hd1
  obtain ⟨C, hC, hgrow⟩ := hm
  let U : ℝ := 2 + (2 : ℝ) ^ k + (2 : ℝ) ^ (k - 1) + 2 * C
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hq : 0 < (2 : ℝ) ^ (k - 1) := by positivity
  have hU1 : 1 ≤ U := by
    unfold U
    linarith only [hp, hq, hC]
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one hU1
  have hpU : (2 : ℝ) ^ k ≤ U := by
    unfold U
    linarith only [hp, hq, hC]
  have hqU : (2 : ℝ) ^ (k - 1) ≤ U := by
    unfold U
    linarith only [hp, hq, hC]
  have hCU : C ≤ U := by
    unfold U
    linarith only [hp, hq, hC]
  refine ⟨A * U, mul_pos hA hU, ?_⟩
  intro m hm4 F hev hgood t ht
  letI := gas_probability m
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hgood' := hl.symm hm1 F hev hgood
  have hbal := hl.entropyLaw hm1 F hev hgood.1 hgood.2.2
  have hcount : 0 < Count m := by
    unfold Count
    positivity
  obtain ⟨hm0, hw0⟩ := power_lower hgood hk1
  have hwn (s : ℝ) (hs' : 0 ≤ s) :
      0 ≤ weighted (F s) (powerWeight k) := by
    have hgs := hgood' s hs'
    have hhn : 0 ≤ h (πN m) (F s) := by
      unfold h
      exact div_nonneg (H_nonneg hgs.1) hcount.le
    exact hhn.trans (power_lower hgs hk1).2
  have hinit : 1 ≤ 1 + moment (πN m) (F 0) k := by
    linarith only [hm0]
  have hmoment (s : ℝ) (hs' : 0 ≤ s) :
      moment (πN m) (F s) k ≤ U * (1 + moment (πN m) (F 0) k) * (1 + s) := by
    have hb := (hgrow m hm2 F hev hgood s hs').2.2.1
    refine hb.trans ?_
    simpa only [mul_one] using
      (moderate_linear_bound hqU hC.le hCU hs' (zero_le_one.trans hinit) hinit)
  constructor
  · intro K hK hcap
    have hKp : 0 < 1 + K := by positivity
    have hcap' := hl.cap hm1 F hev hgood.1 K hcap
    let B : ℝ := U * (1 + K) * (1 + moment (πN m) (F 0) k)
    have hB : 1 + K ≤ B := by
      calc
        1 + K ≤ U * (1 + K) := le_mul_of_one_le_left hKp.le hU1
        _ ≤ B := le_mul_of_one_le_right (mul_nonneg hU.le hKp.le) hinit
    have hBpos : 0 < B := lt_of_lt_of_le hKp hB
    have hhB : h (πN m) (F 0) ≤ B := by
      calc
        h (πN m) (F 0) ≤ K := entropy_cap hgood.1 hcap
        _ ≤ 1 + K := by linarith
        _ ≤ B := hB
    have hM (s : ℝ) (hs' : 0 ≤ s) :
        0 < (1 + K) * moment (πN m) (F s) k ∧
        (1 + K) * moment (πN m) (F s) k ≤ B * (1 + s) := by
      have hms := (power_lower (hgood' s hs') hk1).1
      refine ⟨mul_pos hKp (lt_of_lt_of_le zero_lt_one hms), ?_⟩
      calc
        (1 + K) * moment (πN m) (F s) k ≤
            (1 + K) * (U * (1 + moment (πN m) (F 0) k) * (1 + s)) :=
          mul_le_mul_of_nonneg_left (hmoment s hs') hKp.le
        _ = B * (1 + s) := by
          unfold B
          ring
    calc
      h (πN m) (F t) ≤ A * B * (1 + t) ^ (-((1 - δ) / δ)) := by
        refine hprop (fun s => h (πN m) (F s))
          (fun s => (1 + K) * moment (πN m) (F s) k)
          (fun s => production γ (F s)) B hbal hBpos hhB hM ?_ t ht
        intro s hs'
        apply cost_test
        intro d hd'
        exact (hstatic m hm4 (F s) (hgood' s hs') d hd').1 K hK (hcap' s hs')
      _ = A * U * (1 + K) * (moment (πN m) (F 0) k + 1) *
          (1 + t) ^ (-((2 * k - 2 - |γ|) / |γ|)) := by
        rw [he]
        unfold B
        ring
  · let B : ℝ := U * (totalPower (F 0) k + 1)
    have hw0n := hwn 0 le_rfl
    have hbase : 0 < totalPower (F 0) k + 1 := by
      unfold totalPower
      linarith only [hm0, hw0n]
    have hBpos : 0 < B := mul_pos hU hbase
    have hhB : h (πN m) (F 0) ≤ B := by
      calc
        h (πN m) (F 0) ≤ totalPower (F 0) k + 1 := by
          unfold totalPower
          linarith only [hm0, hw0]
        _ ≤ B := le_mul_of_one_le_left hbase.le hU1
    have hM (s : ℝ) (hs' : 0 ≤ s) :
        0 < totalPower (F s) k ∧ totalPower (F s) k ≤ B * (1 + s) := by
      have hms := (power_lower (hgood' s hs') hk1).1
      have hws := (hgrow m hm2 F hev hgood s hs').2.1
      have hwbound :
          weighted (F s) (powerWeight k) ≤
            U * weighted (F 0) (powerWeight k) * (1 + s) :=
        hws.trans (moderate_linear_bound hpU hC.le hCU hs' hw0n hw0)
      constructor
      · unfold totalPower
        exact add_pos_of_nonneg_of_pos (hwn s hs')
          (lt_of_lt_of_le zero_lt_one hms)
      · calc
          totalPower (F s) k ≤
              U * weighted (F 0) (powerWeight k) * (1 + s) +
              U * (1 + moment (πN m) (F 0) k) * (1 + s) :=
            add_le_add hwbound (hmoment s hs')
          _ = B * (1 + s) := by
            unfold B totalPower
            ring
    calc
      h (πN m) (F t) ≤ A * B * (1 + t) ^ (-((1 - δ) / δ)) := by
        refine hprop (fun s => h (πN m) (F s))
          (fun s => totalPower (F s) k)
          (fun s => production γ (F s)) B hbal hBpos hhB hM ?_ t ht
        intro s hs'
        apply cost_test
        intro d hd'
        exact (hstatic m hm4 (F s) (hgood' s hs') d hd').2.2
      _ = A * U * (totalPower (F 0) k + 1) *
          (1 + t) ^ (-((2 * k - 2 - |γ|) / |γ|)) := by
        rw [he]
        unfold B
        ring

end Landau
