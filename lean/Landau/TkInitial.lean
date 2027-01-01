-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem initial_close (hf : MemLp f 2 (πN n))
    (dense : ∀ η : ℝ≥0∞, 0 < η → ∃ v : Field n,
      MemLp v 2 (πN n) ∧ Q v ≠ ⊤ ∧ eLpNorm (v-f) 2 (πN n) < η)
    {J} (hj : Choose Q J) {η : ℝ} (he : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ distance (J h f) f < η := by
  obtain ⟨v, hv, hq, hd⟩ :=
    dense (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos he))
  have hvf : eLpNorm (v - f) 2 (πN n) ≠ ⊤ :=
    (lt_of_lt_of_le hd le_top).ne
  have hdist : distance v f < η / 2 := by
    have hlt := (ENNReal.toReal_lt_toReal hvf ENNReal.ofReal_ne_top).mpr hd
    simpa only [distance, ENNReal.toReal_ofReal (half_pos he).le] using hlt
  let h : ℝ := η ^ 2 / (4 * ((Q v).toReal + 1))
  have hden : 0 < 4 * ((Q v).toReal + 1) := by positivity
  have hh : 0 < h := div_pos (pow_pos he 2) hden
  have hbudget : h * (4 * ((Q v).toReal + 1)) = η ^ 2 :=
    div_mul_cancel₀ _ hden.ne'
  refine ⟨h, hh, ?_⟩
  have hr := hj h hh f hf
  have hsq : eLpNorm (v - f) 2 (πN n) ^ 2 ≠ ⊤ := by
    rw [pow_two]
    exact ENNReal.mul_ne_top hvf hvf
  have hmul : ENNReal.ofReal h * Q v ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq
  have hfin : objective Q h f v ≠ ⊤ := by
    unfold objective
    exact ENNReal.add_ne_top.mpr ⟨hsq, hmul⟩
  have hle : eLpNorm (J h f - f) 2 (πN n) ^ 2 ≤ objective Q h f v := by
    calc
      _ ≤ objective Q h f (J h f) := by
        unfold objective
        exact le_add_of_nonneg_right bot_le
      _ ≤ objective Q h f v := hr.minimum v hv
  have hbound : distance (J h f) f ^ 2 ≤
      distance v f ^ 2 + h * (Q v).toReal := by
    have hm := ENNReal.toReal_mono hfin hle
    unfold objective at hm
    rw [ENNReal.toReal_add hsq hmul] at hm
    simpa only [distance, pow_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hh.le] using hm
  have hd0 : 0 ≤ distance v f := ENNReal.toReal_nonneg
  have hd2 := mul_self_lt_mul_self hd0 hdist
  apply lt_of_not_ge
  intro hge
  have hlarge := mul_self_le_mul_self he.le hge
  nlinarith only [hbound, hbudget, hh, hd2, hlarge, sq_nonneg η]

end TimeStep

end Landau
