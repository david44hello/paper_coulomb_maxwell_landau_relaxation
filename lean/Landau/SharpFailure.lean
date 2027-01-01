-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpTailZero
public import Landau.SharpPowerLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma scaled_power_obstruction (hs : FiniteSharp γ) {β A : ℝ}
    (ha : 0 < A) (hb : β < -γ/2) :
    ¬ (∀ m : ℕ, 4 ≤ m → ∀ F : Field m, Good F →
      entropy F ≤ ENNReal.ofReal (A * (21 * Count m)^β) * production γ F) := by
  intro hbound
  obtain ⟨D, c, hD, hc, hseq⟩ := hs
  have hsmall : ∀ᶠ m : ℕ in atTop,
      A * D * (21 * Count m)^β * (Count m)^(γ/2) < c :=
    (tendsto_order.1 (small_power (C := A * D) hb)).2 c hc
  obtain ⟨m, hm, hF, hlt⟩ :=
    ((eventually_ge_atTop (4 : ℕ)).and (hseq.and hsmall)).exists
  obtain ⟨F, _, _, hg, hlow, hprod⟩ := hF
  have hN : 0 < Count m := by
    unfold Count
    positivity
  have hcoef : 0 ≤ A * (21 * Count m)^β := by
    positivity
  have hent := hbound m hm F hg
  rw [entropy, if_pos hg.2.2] at hent
  have hupper :
      ENNReal.ofReal c ≤
        ENNReal.ofReal (A * D * (21 * Count m)^β * (Count m)^(γ/2)) := by
    calc
      ENNReal.ofReal c ≤ ENNReal.ofReal (h (πN m) F) :=
        ENNReal.ofReal_le_ofReal hlow
      _ ≤ ENNReal.ofReal (A * (21 * Count m)^β) * production γ F := hent
      _ ≤ ENNReal.ofReal (A * (21 * Count m)^β) *
          ENNReal.ofReal (D * (Count m)^(γ/2)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ENNReal.ofReal (A * D * (21 * Count m)^β * (Count m)^(γ/2)) := by
        rw [← ENNReal.ofReal_mul hcoef]
        congr 1
        ring
  exact (not_lt_of_ge hupper) ((ENNReal.ofReal_lt_ofReal_iff hc).2 hlt)

theorem finite_power_obstruction (hs : FiniteSharp γ) {β C : ℝ} (hc : 0 < C)
    (hb : β < -γ/2) :
    ¬ MasterPower γ β C ∧
    ¬ (∀ m : ℕ, 4 ≤ m → ∀ F : Field m, Good F →
      entropy F ≤ ENNReal.ofReal (C*(Count m)^β) * production γ F) := by
  constructor
  · intro hmaster
    apply scaled_power_obstruction hs hc hb
    intro m hm F hg
    have hN : (6 : ℝ) ≤ Count m := by
      unfold Count
      exact_mod_cast (show 6 ≤ m + 2 by omega)
    have hl : 48 ≤ 21 * Count m := by
      linarith
    obtain ⟨ht, he, _⟩ := no_remainder (L := 21 * Count m) F le_rfl
    simpa only [ht, he, mul_zero, ENNReal.ofReal_zero, zero_add, add_zero] using
      hmaster m hm (21 * Count m) hl F hg
  · intro hbound
    have hp : 0 < (21 : ℝ)^β := Real.rpow_pos_of_pos (by norm_num) _
    apply scaled_power_obstruction hs (div_pos hc hp) hb
    intro m hm F hg
    have hN : 0 ≤ Count m := by
      unfold Count
      positivity
    have heq : C / (21 : ℝ)^β * (21 * Count m)^β = C * (Count m)^β := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 21) hN,
        ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    rw [heq]
    exact hbound m hm F hg

end Sharp

end Landau
