-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma sq_gap {a x y z : ℝ≥0∞} (hle : x + y ^ 2 ≤ a) (hlt : a < x + z ^ 2) :
    y ≤ z := by
  by_contra hyz
  have hzy : z ≤ y := (not_le.mp hyz).le
  have hsq : z ^ 2 ≤ y ^ 2 := by gcongr
  exact absurd (hlt.trans_le ((add_le_add le_rfl hsq).trans hle)) (lt_irrefl a)

private lemma lt_add_sq {a e : ℝ≥0∞} (ha : a ≠ ⊤) (he : 0 < e) : a < a + e ^ 2 :=
  ENNReal.lt_add_right ha (pow_ne_zero 2 he.ne')

private lemma grid_index {a e : ℝ≥0∞} {c : ℕ → ℝ≥0∞} (ha : a ≠ ⊤) (he : 0 < e)
    (hl : a ≤ ⨆ k, c k) : ∃ k, a < c k + e ^ 2 := by
  by_contra hno
  have hall : ∀ k, c k + e ^ 2 ≤ a := fun k => not_lt.mp fun hk => hno ⟨k, hk⟩
  have hsup : (⨆ k, c k) + e ^ 2 ≤ a := by
    rw [ENNReal.iSup_add]
    exact iSup_le hall
  exact absurd ((lt_add_sq ha he).trans_le ((add_le_add hl le_rfl).trans hsup)) (lt_irrefl a)

theorem near_minimum {α : Type} {l : Filter α} [l.NeBot] (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (b d : α → ℝ≥0∞) (h : ∀ᶠ i in l, a + d i ^ 2 ≤ b i)
    (hu : limsup b l ≤ a) : Tendsto d l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have hb : ∀ᶠ i in l, b i < a + e ^ 2 :=
    eventually_lt_of_limsup_lt (hu.trans_lt (lt_add_sq ha he))
  filter_upwards [h, hb] with i hi hbi
  exact sq_gap hi hbi

theorem upper_from_grid {a : ℝ≥0∞} {b d : ℝ → ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : ∀ ε ∈ Ioc (0:ℝ) 1, b ε ≤ a)
    (hh : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ k, ε ≤ level k → b (level k) + d ε ^ 2 ≤ a)
    (hl : a ≤ ⨆ k, b (level k)) : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨k, hk⟩ := grid_index ha he hl
  filter_upwards [Ioc_mem_nhdsGT (level_range k).1] with ε hε
  exact sq_gap (hh ε ⟨hε.1, hε.2.trans (level_range k).2⟩ k hε.2) hk

end Landau
