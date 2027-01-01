-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth
public import Landau.MarkBorel
public import Landau.MarkPos
public import Landau.EtaBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma mark_log_bound {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    ‖y * log y‖ ≤ ‖x * log x‖ + 1 := by
  simp only [Real.norm_eq_abs]
  have he := eta_nonnegative hy
  unfold eta at he
  have hu : y * log y ≤ |x * log x| := by
    rcases le_or_gt y 1 with hy1 | hy1
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hy (Real.log_nonpos hy hy1))
        (abs_nonneg _)
    · have hyp : 0 < y := lt_trans zero_lt_one hy1
      exact le_trans
        (mul_le_mul hyx (Real.log_le_log hyp hyx)
          (Real.log_nonneg hy1.le) (hy.trans hyx))
        (le_abs_self _)
  apply abs_le.mpr
  constructor
  · linarith [abs_nonneg (x * log x)]
  · linarith

theorem mark_integrable {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    {F : Field n} (hf : Density (πN n) F) (hh : FiniteH (πN n) F) (J : Finset (Idx n)) :
    FiniteH (πN n) (sector F (fun s => ψ s ^ 2) J) := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have hm := (mark_meas hc hf.meas J).1
  unfold FiniteH at hh ⊢
  have hint : Integrable (fun x => ‖F x * log (F x)‖ + 1) (πN n) :=
    hh.norm.add (integrable_const (1 : ℝ))
  refine hint.mono' (hm.mul hm.log).aestronglyMeasurable ?_
  filter_upwards [hf.nonneg] with x hx
  have hw := mark_prob hc x J
  have hs : 0 ≤ sector F (fun s => ψ s ^ 2) J x ∧
      sector F (fun s => ψ s ^ 2) J x ≤ F x := by
    unfold sector
    by_cases ha : x ∈ admissible J
    · rw [Set.indicator_of_mem ha]
      exact ⟨mul_nonneg hx hw.1, mul_le_of_le_one_right hx hw.2⟩
    · rw [Set.indicator_of_notMem ha]
      exact ⟨le_rfl, hx⟩
  exact mark_log_bound hs.1 hs.2

end Landau
