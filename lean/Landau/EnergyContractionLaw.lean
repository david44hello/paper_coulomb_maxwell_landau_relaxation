-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DirichletEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace EnergyProof
variable {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞}

private lemma contraction_sq {T : ℝ → ℝ} (ht : LipschitzWith 1 T) (a b : ℝ) :
    (T a - T b) * (T a - T b) ≤ (a - b) * (a - b) := by
  have hab : |T a - T b| ≤ |a - b| := by
    simpa [Real.dist_eq] using ht.dist_le_mul a b
  have hsq : |T a - T b| ^ 2 ≤ |a - b| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs, sq_abs] at hsq
  simpa only [pow_two] using hsq

private lemma increment_contraction (th : MarkovTheory) (hs : Generated Q S)
    (f : Field n) (hf : MemLp f 2 (πN n)) (T : ℝ → ℝ)
    (ht : LipschitzWith 1 T) (hg : MemLp (T ∘ f) 2 (πN n))
    (t : ℝ) (htpos : 0 < t) :
    increment S t (T ∘ f) (T ∘ f) ≤ increment S t f f := by
  obtain ⟨J, _, _, hpair⟩ := th.pair hs t htpos
  obtain ⟨hfi, hfe⟩ := hpair f f hf hf
  obtain ⟨hgi, hge⟩ := hpair (T ∘ f) (T ∘ f) hg hg
  have hmul : 2 * increment S t (T ∘ f) (T ∘ f) ≤
      2 * increment S t f f := by
    rw [← hge, ← hfe]
    apply integral_mono hgi hfi
    intro z
    exact contraction_sq ht (f z.1) (f z.2)
  linarith only [hmul]

theorem markov (th : MarkovTheory) (hs : Generated Q S)
    (f : Field n) (hf : MemLp f 2 (πN n)) (T : ℝ → ℝ) (hT : T 0 = 0)
    (ht : LipschitzWith 1 T) (hg : MemLp (T ∘ f) 2 (πN n)) :
    Q (T ∘ f) ≤ Q f := by
  rw [hs.quadratic (T ∘ f) hg, hs.quadratic f hf]
  refine iSup_mono fun t => ?_
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right
    (increment_contraction th hs f hf T ht hg t.val t.property)
    t.property.le

end EnergyProof

end Landau
