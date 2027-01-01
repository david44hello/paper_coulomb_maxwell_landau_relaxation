-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage
public import Landau.ResolventComplete

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

theorem flux_limit {u : ℕ → Gas n → V}
    (hm : ∀ k, MemLp (u k) 2 (πN n))
    (ht : Tendsto (fun p : ℕ × ℕ => eLpNorm (u p.1 - u p.2) 2 (πN n)^2)
      atTop (𝓝 0)) :
    ∃ g : Gas n → V, MemLp g 2 (πN n) ∧
      Tendsto (fun k => eLpNorm (u k - g) 2 (πN n)) atTop (𝓝 0) := by
  let v : ℕ → Lp V 2 (πN n) := fun k => (hm k).toLp (u k)
  have hv (k : ℕ) : ⇑(v k) =ᵐ[πN n] u k :=
    (hm k).coeFn_toLp
  have hd (i : ℕ) (w : Lp V 2 (πN n)) (f : Gas n → V)
      (hw : ⇑w =ᵐ[πN n] f) :
      edist (v i) w = eLpNorm (u i - f) 2 (πN n) := by
    rw [edist_dist, dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal]
    · exact eLpNorm_congr_ae ((Lp.coeFn_sub (v i) w).trans ((hv i).sub hw))
    · exact (Lp.memLp (v i - w)).eLpNorm_lt_top.ne
  have hc : CauchySeq v := by
    refine EMetric.cauchySeq_iff.mpr ?_
    intro ε hε
    have hε2 : 0 < ε ^ 2 :=
      bot_lt_iff_ne_bot.mpr (pow_ne_zero 2 hε.ne')
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 (ε ^ 2) hε2)
    refine ⟨max N.1 N.2, ?_⟩
    intro i hi j hj
    have hsq : eLpNorm (u i - u j) 2 (πN n) ^ 2 < ε ^ 2 :=
      hN (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
    rw [hd i (v j) (u j) (hv j)]
    exact lt_of_not_ge fun hge =>
      hsq.not_ge (pow_le_pow_left₀ bot_le hge 2)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⇑g, Lp.memLp g, ?_⟩
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact (ha.not_ge bot_le).elim
  · intro ε hε
    filter_upwards [EMetric.tendsto_nhds.mp hg ε hε] with k hk
    rwa [hd k g ⇑g EventuallyEq.rfl] at hk

end ClosureForm

end Landau
