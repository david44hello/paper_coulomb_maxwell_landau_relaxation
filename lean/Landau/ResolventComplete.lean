-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- A bounded sequence comes within `e ^ 2` of its supremum. -/
private lemma resolvent_gap (a : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hb : B ≠ ⊤) (ha : ∀ k, a k ≤ B)
    (e : ℝ≥0∞) (he : 0 < e) : ∃ N, ∀ k, a k < a N + e ^ 2 := by
  have hA : (⨆ k, a k) ≠ ⊤ := ne_top_of_le_ne_top hb (iSup_le ha)
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he.ne'
  have key : ∃ N, (⨆ k, a k) < a N + e ^ 2 := by
    by_contra hno
    have hall : ∀ N, a N + e ^ 2 ≤ ⨆ k, a k :=
      fun N => not_lt.mp fun hN => hno ⟨N, hN⟩
    have hle : (⨆ k, a k) + e ^ 2 ≤ ⨆ k, a k := by
      rw [ENNReal.iSup_add]
      exact iSup_le hall
    exact absurd (ENNReal.lt_add_right hA he2) (not_lt.mpr hle)
  obtain ⟨N, hN⟩ := key
  exact ⟨N, fun k => lt_of_le_of_lt (le_iSup a k) hN⟩

/-- Cancel the common term and take square roots. -/
private lemma resolvent_lt_of_gap {x y d e : ℝ≥0∞} (h1 : x + d ^ 2 ≤ y)
    (h2 : y < x + e ^ 2) : d < e := by
  by_contra hde
  have hsq : e ^ 2 ≤ d ^ 2 := by
    have hle : e ≤ d := not_lt.mp hde
    gcongr
  exact absurd (lt_of_le_of_lt h1 h2) (not_lt.mpr (add_le_add le_rfl hsq))

theorem resolvent_cauchy {n : ℕ} (u : ℕ → Field n) (hu : ∀ k, MemLp (u k) 2 (πN n))
    (a : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hb : B ≠ ⊤) (ha : ∀ k, a k ≤ B)
    (h : ∀ i j, i ≤ j → a i + eLpNorm (u j - u i) 2 (πN n)^2 ≤ a j) :
    ∃ v : Field n, MemLp v 2 (πN n) ∧
      Tendsto (fun k => eLpNorm (u k - v) 2 (πN n)) atTop (𝓝 0) := by
  have hc : CauchySeq (fun k => (hu k).toLp (u k)) := by
    refine EMetric.cauchySeq_iff'.mpr fun e he => ?_
    obtain ⟨N, hN⟩ := resolvent_gap a B hb ha e he
    refine ⟨N, fun k hk => ?_⟩
    have hlt : eLpNorm (u k - u N) 2 (πN n) < e :=
      resolvent_lt_of_gap (h N k hk) (hN k)
    exact (Lp.edist_toLp_toLp (u k) (u N) (hu k) (hu N)).trans_lt hlt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, Lp.memLp L, ?_⟩
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu L (Lp.memLp L)).mp ?_
  rw [Lp.toLp_coeFn L (Lp.memLp L)]
  exact hL

end Landau
