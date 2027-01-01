-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.AdjointDecay
public import Landau.RegularLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem entropy_L1_lsc {n : ℕ} (q : ℕ → Field n) (f : Field n)
    (hq : ∀ k, Density (πN n) (q k) ∧ FiniteH (πN n) (q k))
    (hf : Density (πN n) f)
    (h : Tendsto (fun k => eLpNorm (q k - f) 1 (πN n)) atTop (𝓝 0)) :
    entropy f ≤ liminf (fun k => entropy (q k)) atTop := by
  by_contra hcon
  have hlt : liminf (fun k => entropy (q k)) atTop < entropy f := not_le.mp hcon
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  -- a subsequence along which the entropy stays below `c`
  have hfreq : ∃ᶠ k in atTop, entropy (q k) < c :=
    frequently_lt_of_liminf_lt (h := hc1)
  obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hfreq
  -- a further subsequence which converges almost everywhere
  have h' : Tendsto (fun k => eLpNorm (q (φ k) - f) 1 (πN n)) atTop (𝓝 0) :=
    h.comp hφ.tendsto_atTop
  have hm : TendstoInMeasure (πN n) (fun k => q (φ k)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h'
  obtain ⟨s, _, hae⟩ := hm.exists_seq_tendsto_ae
  have hlsc : entropy f ≤ liminf (fun k => entropy (q (φ (s k)))) atTop :=
    shell_lsc (fun k => q (φ (s k))) f (fun k => hq (φ (s k))) hf hae
  have hle : liminf (fun k => entropy (q (φ (s k)))) atTop ≤ c :=
    liminf_le_of_frequently_le'
      (Eventually.of_forall (fun k => (hφc (s k)).le)).frequently
  exact absurd (hlsc.trans hle) (not_le.mpr hc2)

end Landau
