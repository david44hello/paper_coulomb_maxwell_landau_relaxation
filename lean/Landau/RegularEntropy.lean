-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FastEntropy
public import Landau.LinePenalty

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

private theorem first_low_scale {D E : ℝ≥0∞} {u : ℝ} (hn : 4 ≤ n) (hu : 0 < u)
    (h : ENNReal.ofReal u * D ≤ ENNReal.ofReal (3 * Count n) * E) :
    ENNReal.ofReal (8/(Count n*((n:ℝ)-2))*u) * D ≤ ENNReal.ofReal (1200/Count n) * E := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-2 := by linarith
  have hm := count_pos n
  apply row_scale hu (by positivity) (by positivity) _ h
  field_simp
  unfold Count
  push_cast
  linarith

private theorem first_high_scale {D E : ℝ≥0∞} {u : ℝ} (hn : 4 ≤ n) (hu : 1/100 ≤ u)
    (h : ENNReal.ofReal u * D ≤ ENNReal.ofReal (3 * Count n) * E) :
    ENNReal.ofReal (2/((n:ℝ)-1)/Count n) * D ≤ ENNReal.ofReal (1200/Count n) * E := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hm := count_pos n
  apply row_scale (by linarith : 0 < u) (by positivity) (by positivity) _ h
  field_simp
  unfold Count
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hu hd.le]

theorem first_entropy (be : RowBakryEmery) (sob : RowSobolev) (ht : ThreeSpheres)
    (hn : 4 ≤ n) (C : Spectrum)
    (hb : ∀ z : V, ‖z‖ ^ 2 = inner ℝ (C.e 0) z ^ 2 + inner ℝ (C.e 1) z ^ 2 +
      inner ℝ (C.e 2) z ^ 2)
    {F : Field n} (hf : positiveSmooth F) :
    oneRow (fun u => particleAtom (Count n) (rowMeanOne C F u)) ≤
      particleAtom (Count n) (rowAverage C F) +
      ENNReal.ofReal (1200 / Count n) * fiberEnergy C (fun x => √(F x)) +
      ENNReal.ofReal 56 * three (fun u v w => linePenalty F (assemble C u v w)) := by
  have hs := supported_rows
  have hg := first_regular hn C hf
  have hp := positive_rowMeanOne C hf
  have hm := mean_all_rows hs hn C hf
  have hu := (spectrum_bounds C).2.2.1
  let D := oneRow (level1 C F Real.sqrt)
  let E := fiberEnergy C (fun x => √(F x))
  have h : ENNReal.ofReal C.u * D ≤ ENNReal.ofReal (3 * Count n) * E :=
    ((ht n hn C).2 F hf).2.2
  by_cases hbad : C.u < 1/100
  · by_cases hD : D = ⊤
    · have htop : E = ⊤ := by
        by_contra he
        rw [hD,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hu).ne'] at h
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top he (top_unique h)
      have hp' : 0 < 1200/Count n := by have := count_pos n; positivity
      change oneRow _ ≤ _ + ENNReal.ofReal (1200/Count n) * E + _
      rw [htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp').ne',add_top,top_add]
      exact le_top
    have hhi : C.u ≤ 1 := by linarith
    have hstep := first_small sob hs hn hg hp hu hhi hm (ENNReal.toReal_nonneg (a := D))
      (ENNReal.ofReal_toReal hD).ge
    rw [ENNReal.ofReal_toReal hD] at hstep
    exact hstep.trans (add_le_add (add_le_add le_rfl (first_low_scale hn hu h))
      (line_penalty hn C hb hbad hf))
  · have hstep := row_bakry be hn .nil hg hp
    rw [hm,List.length_nil,Nat.cast_zero,sub_zero] at hstep
    exact hstep.trans ((add_le_add le_rfl (first_high_scale hn (le_of_not_gt hbad) h)).trans
      le_self_add)

theorem regular_entropy (be : RowBakryEmery) (sob : RowSobolev) (ht : ThreeSpheres)
    (hp : ∀ (C : Spectrum) (z : V), ‖z‖ ^ 2 = inner ℝ (C.e 0) z ^ 2 +
      inner ℝ (C.e 1) z ^ 2 + inner ℝ (C.e 2) z ^ 2) :
    RegularEntropy := by
  intro n hn C F hf
  have h := fast_entropy be supported_rows ht hn C hf
  have h1 := first_entropy be sob ht hn C (hp C) hf
  refine h.trans ((add_le_add h1 le_rfl).trans ?_)
  have hm := count_pos n
  rw [add_right_comm,add_assoc (particleAtom _ _),← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show 1200 / Count n + 24 / Count n = 1224 / Count n by ring]
  exact le_rfl

end Landau
