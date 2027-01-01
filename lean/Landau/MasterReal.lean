-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.EntropyBasic
public import Landau.EnergyMoment

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem tail_nonneg {n : ℕ} {F : Field n} (hf : Density (πN n) F) (L : ℝ) :
    0 ≤ tail F L := by
  unfold tail
  apply integral_nonneg_of_ae
  apply ae_restrict_of_ae
  filter_upwards [hf.nonneg] with x hx
  exact mul_nonneg (sq_nonneg _) hx

theorem master_real {γ C : ℝ} (hc : 0 < C) (hm : Master γ C)
    {n : ℕ} (hn : 4 ≤ n) {F : Field n} (hg : Good F) {d : ℝ} (hd : atCost γ F d)
    {L : ℝ} (hl : 48 ≤ L) :
    h (πN n) F ≤ badEntropy F L + C * L ^ (|γ|/2) * d + C * tail F (L/7) := by
  have hb : 0 ≤ badEntropy F L := by
    unfold badEntropy
    apply div_nonneg _ (by unfold Count; positivity)
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [hg.1.nonneg] with x hx
    exact mul_nonneg hx (le_max_right _ _)
  have hL : 0 ≤ L := by linarith
  have hcoef : 0 ≤ C * L ^ (|γ| / 2) :=
    mul_nonneg hc.le (Real.rpow_nonneg hL _)
  have hprod : 0 ≤ C * L ^ (|γ| / 2) * d :=
    mul_nonneg hcoef hd.1
  have ht : 0 ≤ C * tail F (L / 7) :=
    mul_nonneg hc.le (tail_nonneg hg.1 _)
  have he := hm n hn L hl F hg.1 hg.2.1 hg.2.2
  rw [entropy, if_pos hg.2.2] at he
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hb hprod) ht)).mp
  rw [ENNReal.ofReal_add (add_nonneg hb hprod) ht,
    ENNReal.ofReal_add hb hprod, ENNReal.ofReal_mul hcoef]
  exact he.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.2 bot_le)) le_rfl)

theorem cost_test {n : ℕ} {γ b : ℝ} {F : Field n}
    (h : ∀ d : ℝ, atCost γ F d → b ≤ d) : ENNReal.ofReal b ≤ production γ F := by
  by_cases hp : production γ F = ⊤
  · rw [hp]
    exact le_top
  have he := ENNReal.ofReal_toReal hp
  have hd : atCost γ F (production γ F).toReal :=
    ⟨ENNReal.toReal_nonneg, he.ge⟩
  exact (ENNReal.ofReal_le_ofReal (h _ hd)).trans he.le

end Landau
