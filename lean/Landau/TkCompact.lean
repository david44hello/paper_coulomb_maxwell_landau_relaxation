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

theorem strong_of_uniform (hp : ∀ ε ∈ Ioc (0:ℝ) 1, Generated (A ε) (U ε))
    (hs : Generated Q S) (hu : ∀ f, MemLp f 2 (πN n) → Uniform U S f) :
    strongCompact U S := by
  intro f hf T hT
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ a from bot_le) ha).elim
  · intro b hb
    obtain ⟨r, hr, hrb⟩ := exists_between hb
    have hrfin : r ≠ ⊤ := ne_of_lt (hrb.trans_le le_top)
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrfin
    have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [hI, hu f hf T r.toReal hT hrpos] with ε hε hdist
    refine lt_of_le_of_lt (iSup_le fun t => ?_) hrb
    have ht : 0 ≤ t.val := t.property.1
    have hU := ((hp ε hε).contraction 2 (by norm_num) t.val ht f hf).1
    have hS := (hs.contraction 2 (by norm_num) t.val ht f hf).1
    have hfin : eLpNorm (U ε t.val f - S t.val f) 2 (πN n) ≠ ⊤ :=
      ne_of_lt (hU.sub hS).eLpNorm_lt_top
    have hle := ENNReal.ofReal_le_ofReal (hdist t.val t.property)
    unfold distance at hle
    rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_toReal hrfin] at hle
    exact hle

end TimeStep

end Landau
