-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem drift_envelope {s K c C : ℝ} (hs : 0 < s) (hk : 13 ≤ K) (hc : 0 < c)
    (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y Q : ℝ, 0 ≤ Y → Y ≤ X →
      Q ≤ C*(1+X)^(s/2)*(1+Y)^(s/2) →
      (K ≤ X → Y ≤ 12 → Q ≤ -c * (1+X)^s) →
      Q ≤ B*(1+X)^(s/2)*(1+Y)^(s/2) -
        c*((1+X)^s*(1-Y/12)+(1+Y)^s*(1-X/12)) := by
  have hK : 0 ≤ K := by linarith
  have hpad : 0 ≤ 2*c*(1+K)^s := by positivity
  refine ⟨C + 2*c*(1+K)^s, add_pos_of_pos_of_nonneg hC hpad, ?_⟩
  intro X Y Q hy hyx hQ hneg
  have hx : 0 ≤ X := hy.trans hyx
  have hxhalf : 1 ≤ (1+X)^(s/2) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hyhalf : 1 ≤ (1+Y)^(s/2) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hprod : 1 ≤ (1+X)^(s/2)*(1+Y)^(s/2) := by
    simpa only [one_mul] using
      (mul_le_mul hxhalf hyhalf zero_le_one (zero_le_one.trans hxhalf))
  have hboost :
      C*(1+X)^(s/2)*(1+Y)^(s/2) + 2*c*(1+K)^s ≤
        (C + 2*c*(1+K)^s)*(1+X)^(s/2)*(1+Y)^(s/2) := by
    linarith only [mul_le_mul_of_nonneg_left hprod hpad]
  have hpos : 0 ≤ C*(1+X)^(s/2)*(1+Y)^(s/2) := by positivity
  have hxbound : (1+X)^s*(1-Y/12) ≤ (1+X)^s :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  by_cases hlarge : K ≤ X
  · have hyterm : (1+Y)^s*(1-X/12) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    by_cases hsmall : Y ≤ 12
    · have hsum :
          (1+X)^s*(1-Y/12)+(1+Y)^s*(1-X/12) ≤ (1+X)^s := by
        linarith only [hxbound, hyterm]
      have hmul := mul_le_mul_of_nonneg_left hsum hc.le
      linarith only [hneg hlarge hsmall, hmul, hboost, hpos, hpad]
    · have hxterm : (1+X)^s*(1-Y/12) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hmul :=
        mul_nonpos_of_nonneg_of_nonpos hc.le (add_nonpos hxterm hyterm)
      linarith only [hQ, hmul, hboost, hpad]
  · have hXK : (1+X)^s ≤ (1+K)^s :=
      Real.rpow_le_rpow (by positivity) (by linarith) hs.le
    have hYK : (1+Y)^s ≤ (1+K)^s :=
      Real.rpow_le_rpow (by positivity) (by linarith) hs.le
    have hybound : (1+Y)^s*(1-X/12) ≤ (1+Y)^s :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have hsum := add_le_add (hxbound.trans hXK) (hybound.trans hYK)
    have hmul := mul_le_mul_of_nonneg_left hsum hc.le
    linarith only [hQ, hmul, hboost]

end Landau
