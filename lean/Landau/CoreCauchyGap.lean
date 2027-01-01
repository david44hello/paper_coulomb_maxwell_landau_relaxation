-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

open scoped NNReal in
private lemma gap_lt_add {x ε : ℝ≥0∞} (hx : x ≠ ⊤) (hε : 0 < ε) :
    x < x + ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  refine lt_of_lt_of_le (b := x + δ) ?_ (add_le_add le_rfl hδε.le)
  have hδfin : δ ≠ ⊤ := (hδε.trans_le le_top).ne
  lift x to ℝ≥0 using hx
  lift δ to ℝ≥0 using hδfin
  have hδ' : 0 < δ := by exact_mod_cast hδ
  exact_mod_cast (lt_add_of_pos_right x hδ')

private lemma gap_eventually_add (c : ℕ × ℕ → ℝ≥0∞)
    {x t ε : ℝ≥0∞} (hc : x ≤ liminf c atTop) (ht : t < x + ε) :
    ∀ᶠ p in atTop, t < c p + ε := by
  let S : Set ℝ≥0∞ := {s | ∀ᶠ p in atTop, s ≤ c p}
  have hS : x ≤ sSup S := hc
  have hzero : (0 : ℝ≥0∞) ∈ S := by
    change ∀ᶠ p in atTop, (0 : ℝ≥0∞) ≤ c p
    exact Eventually.of_forall fun _ => bot_le
  letI : Nonempty S := ⟨⟨0, hzero⟩⟩
  have hsup : x ≤ ⨆ s : S, s.val := by
    refine hS.trans (sSup_le ?_)
    intro y hy
    exact le_iSup (fun s : S => s.val) ⟨y, hy⟩
  have ht' : t < (⨆ s : S, s.val) + ε :=
    ht.trans_le (add_le_add hsup le_rfl)
  rw [ENNReal.iSup_add] at ht'
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp ht'
  have hsc : ∀ᶠ p in atTop, s.val ≤ c p := s.property
  filter_upwards [hsc] with p hp
  exact hs.trans_le (add_le_add hp le_rfl)

theorem gap (a b c : ℕ × ℕ → ℝ≥0∞) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 r))
    (hc : 4*r ≤ liminf c atTop)
    (d : ℕ × ℕ → ℝ≥0∞) (hd : ∀ p, c p + d p = 2 * a p + 2 * b p) :
    Tendsto d atTop (𝓝 0) := by
  have hfin : 4 * r ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) hr
  have hsum : Tendsto (fun p => c p + d p) atTop (𝓝 (4 * r)) := by
    rw [show (4 : ℝ≥0∞) * r = (r + r) + (r + r) by ring]
    simp only [hd, two_mul]
    exact (ha.add ha).add (hb.add hb)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ x from bot_le) hx).elim
  · intro ε hε
    obtain ⟨t, ht, ht'⟩ := exists_between (gap_lt_add hfin hε)
    have hupper : ∀ᶠ p in atTop, c p + d p < t :=
      (tendsto_order.1 hsum).2 t ht
    have hlower : ∀ᶠ p in atTop, t < c p + ε :=
      gap_eventually_add c hc ht'
    filter_upwards [hupper, hlower] with p hp hq
    refine lt_of_not_ge fun h => ?_
    exact (not_lt_of_ge (add_le_add le_rfl h)) (hp.trans hq)

end ClosureForm

end Landau
