-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.WeightLower
public import Landau.MasterReal
public import Landau.ExpProp

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem moderate_exp_of_gaussian {γ : ℝ} (hγ : γ < 0)
    (hs : StaticN γ) (hl : EvolutionLaw γ) (hm : GaussianMoment γ) :
    ModerateExp γ := by
  have ha : 0 < aStar := by norm_num [aStar]
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hq : 0 < |γ| / 2 := div_pos (abs_pos.mpr (ne_of_lt hγ)) htwo
  have hpow : 1 / (|γ| / 2 + 1) = 2 / (2 + |γ|) := by
    have h₁ : 0 < |γ| / 2 + 1 := by positivity
    have h₂ : 0 < 2 + |γ| := by positivity
    apply (div_eq_div_iff h₁.ne' h₂.ne').2
    ring
  obtain ⟨C, c, _, hc, _, _, hstatic⟩ := hs
  obtain ⟨A, hA, htest⟩ := hstatic 2 aStar htwo le_rfl ha
  obtain ⟨P, k, hP, hk, hprop⟩ := exponential_propagate hc ha hq hA
  have hr : 0 ≤ 20 / aStar := by positivity
  have hfac : 1 ≤ 1 + 20 / aStar := le_add_of_nonneg_right hr
  have hfacpos : 0 < 1 + 20 / aStar := lt_of_lt_of_le zero_lt_one hfac
  refine ⟨P * (1 + 20 / aStar), k, mul_pos hP hfacpos, hk, ?_⟩
  intro m hm4 F he hg t ht
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hgood := hl.symm hm1 F he hg
  have hbal := hl.entropyLaw hm1 F he hg.1 hg.2.2
  have hlower (s : ℝ) (hs' : 0 ≤ s) :=
    exp_lower (hgood s hs') htwo ha
  have hlower0 := exp_lower hg htwo ha
  have hE0 : 1 ≤ expMoment (F 0) 2 aStar := hlower0.1
  have hW0 : 0 ≤ weighted (F 0) (expWeight 2 aStar) :=
    (hbal.nonneg 0 le_rfl).trans hlower0.2
  have hE (s : ℝ) (hs' : 0 ≤ s) :
      expMoment (F s) 2 aStar ≤
        (1 + 20 / aStar) * expMoment (F 0) 2 aStar := by
    refine (hm m hm2 F he hg s hs').1.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hr hE0)
  have decay (M : ℝ → ℝ) (b : ℝ) (hb : 1 ≤ b)
      (hM : ∀ s : ℝ, 0 ≤ s →
        h (πN m) (F s) ≤ M s ∧ M s ≤ (1 + 20 / aStar) * b)
      (hd : ∀ s : ℝ, 0 ≤ s → 0 < h (πN m) (F s) →
        ∀ d : ℝ, atCost γ (F s) d →
          c * h (πN m) (F s) /
            (1 + 2 / aStar * log (A * M s / h (πN m) (F s))) ^ (|γ| / 2) ≤ d) :
      h (πN m) (F t) ≤ P * (1 + 20 / aStar) * b *
        exp (-(k * t ^ (2 / (2 + |γ|)))) := by
    have hB : 1 ≤ (1 + 20 / aStar) * b :=
      hfac.trans (le_mul_of_one_le_right hfacpos.le hb)
    have hM0 := hM 0 le_rfl
    rw [mul_assoc P (1 + 20 / aStar) b, ← hpow]
    refine hprop (fun s => h (πN m) (F s)) M
      (fun s => production γ (F s)) ((1 + 20 / aStar) * b)
      hbal hB (hM0.1.trans hM0.2) hM ?_ t ht
    intro s hs' hpos
    exact cost_test (hd s hs' hpos)
  constructor
  · intro K hK hcap
    have hK1 : 1 ≤ 1 + K := le_add_of_nonneg_right hK
    have hK0 : 0 ≤ 1 + K := zero_le_one.trans hK1
    have hcap' := hl.cap hm1 F he hg.1 K hcap
    rw [mul_assoc (P * (1 + 20 / aStar)) (1 + K) (expMoment (F 0) 2 aStar)]
    refine decay (fun s => (1 + K) * expMoment (F s) 2 aStar)
      ((1 + K) * expMoment (F 0) 2 aStar)
      (hK1.trans (le_mul_of_one_le_right hK0 hE0)) ?_ ?_
    · intro s hs'
      constructor
      · letI := gas_probability m
        calc
          h (πN m) (F s) ≤ K :=
            entropy_cap (hgood s hs').1 (hcap' s hs')
          _ ≤ 1 + K := le_add_of_nonneg_left zero_le_one
          _ ≤ (1 + K) * expMoment (F s) 2 aStar :=
            le_mul_of_one_le_right hK0 (hlower s hs').1
      · rw [mul_left_comm (1 + 20 / aStar) (1 + K)]
        exact mul_le_mul_of_nonneg_left (hE s hs') hK0
    · intro s hs' hpos d hd
      exact (htest m hm4 (F s) (hgood s hs') d hd).1 K hK
        (hcap' s hs') hpos
  · have htot : 1 ≤ totalExp (F 0) 2 aStar :=
      hE0.trans (le_add_of_nonneg_left hW0)
    refine decay (fun s => totalExp (F s) 2 aStar)
      (totalExp (F 0) 2 aStar) htot ?_ ?_
    · intro s hs'
      constructor
      · exact (hlower s hs').2.trans
          (le_add_of_nonneg_right (zero_le_one.trans (hlower s hs').1))
      · have hW : weighted (F s) (expWeight 2 aStar) ≤
            (1 + 20 / aStar) * weighted (F 0) (expWeight 2 aStar) := by
          refine (hm m hm2 F he hg s hs').2.trans ?_
          rw [add_mul, one_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlower0.2 hr)
        unfold totalExp
        rw [mul_add (1 + 20 / aStar)]
        exact add_le_add hW (hE s hs')
    · intro s hs' hpos d hd
      exact (htest m hm4 (F s) (hgood s hs') d hd).2.2 hpos

end Landau
