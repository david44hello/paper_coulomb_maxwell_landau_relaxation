-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss
public import Landau.WindowCharge

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma window_bad_measurable (n : ℕ) (L : ℝ) :
    MeasurableSet (bad n L) := by
  have hsum (s : Finset (Idx n)) :
      Measurable (fun x : Gas n =>
        ∑ i ∈ s, if L < ‖x i‖^2 then ‖x i‖^2 else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine Measurable.add ?_ ih
      have hsq : Measurable (fun x : Gas n => ‖x i‖^2) := by
        fun_prop
      exact Measurable.ite (measurableSet_lt measurable_const hsq)
        hsq measurable_const
  unfold bad
  exact measurableSet_lt measurable_const (hsum Finset.univ)

theorem event_master {n : ℕ} {γ C : ℝ} (hn : 4 ≤ n) (hc : 0 < C) (hm : Master γ C)
    {F : Field n} (hf : Good F) {L r : ℝ} (hL : 48 ≤ L) (hr : 0 < r)
    {A : Set (Gas n)} (hA : MeasurableSet A) (hdis : ∀ x ∈ A, x ∉ bad n L)
    (hs : scarce A r) :
    ENNReal.ofReal r * ENNReal.ofReal (testMass F A) ≤
      ENNReal.ofReal (C*L^(|γ|/2))*production γ F +
      ENNReal.ofReal C * ENNReal.ofReal (tail F (L/7)) + ENNReal.ofReal (3/Count n) := by
  have hcoeff : 0 < C * L ^ (|γ| / 2) :=
    mul_pos hc (Real.rpow_pos_of_pos (by linarith only [hL]) _)
  by_cases htop : production γ F = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoeff).ne']
    simp
  have hd : atCost γ F (production γ F).toReal :=
    ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).ge⟩
  have he := event_entropy hf hA (window_bad_measurable n L) hdis hs
  have hm' := master_real hc hm hn hf hd hL
  have hbound :
      r * testMass F A ≤
        C * L ^ (|γ| / 2) * (production γ F).toReal +
          C * tail F (L/7) + 3 / Count n := by
    linarith only [he, hm']
  have hp : 0 ≤ C * L ^ (|γ| / 2) * (production γ F).toReal :=
    mul_nonneg hcoeff.le hd.1
  have ht : 0 ≤ C * tail F (L/7) :=
    mul_nonneg hc.le (tail_nonneg hf.1 _)
  have hn0 : 0 ≤ 3 / Count n := by
    unfold Count
    positivity
  have htail_mul : ENNReal.ofReal (C * tail F (L/7)) =
      ENNReal.ofReal C * ENNReal.ofReal (tail F (L/7)) :=
    ENNReal.ofReal_mul hc.le
  rw [← ENNReal.ofReal_mul hr.le]
  calc
    _ ≤ ENNReal.ofReal (C * L ^ (|γ| / 2) * (production γ F).toReal +
          C * tail F (L/7) + 3 / Count n) :=
      ENNReal.ofReal_le_ofReal hbound
    _ = _ := by
      rw [ENNReal.ofReal_add (add_nonneg hp ht) hn0,
        ENNReal.ofReal_add hp ht, ENNReal.ofReal_mul hcoeff.le,
        ENNReal.ofReal_toReal htop, htail_mul]

end Landau
