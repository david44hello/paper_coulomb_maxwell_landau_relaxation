-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem radial_upper_pass {n : ℕ} {S : Flow n} {γ b c : ℝ} (hl : radialLimit γ S)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    (bound : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x ∈ shell n,
      drift γ ε φ x ≤ b - c * radial φ x) :
    ∀ᵐ x ∂πN n, drift γ 0 φ x ≤ b - c * radial φ x := by
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hmem (k : ℕ) : ε k ∈ Ioc (0 : ℝ) 1 := by
    change 0 < ((k : ℝ) + 1)⁻¹ ∧ ((k : ℝ) + 1)⁻¹ ≤ 1
    constructor
    · positivity
    · rw [← one_div, div_le_iff₀ (by positivity), one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
          atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [ε, one_div] using ht
    · exact Eventually.of_forall fun k => (hmem k).1
  have hLp : Tendsto (fun k => eLpNorm
      (drift (n := n) γ (ε k) φ - drift γ 0 φ) 2 (πN n)) atTop (𝓝 0) :=
    (hl φ hc).2.comp hε
  have hm : TendstoInMeasure (πN n)
      (fun k => drift γ (ε k) φ) atTop (drift γ 0 φ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2)
    all_goals first | exact hLp | norm_num
  obtain ⟨u, _, hu⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [gas_shell n, hu] with x hx hlim
  exact le_of_tendsto hlim
    (Eventually.of_forall fun k => bound (ε (u k)) (hmem (u k)) x hx)

end Landau
