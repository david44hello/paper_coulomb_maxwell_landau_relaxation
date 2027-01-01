-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

theorem choose_step (ht : 0 < t) {p : ℝ → Prop} (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, p h) :
    ∃ (m : ℕ) (h : ℝ), 0 < h ∧ t = m*h ∧ p h := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hp
  obtain ⟨d, hd, hpd⟩ := hp
  obtain ⟨m, hm⟩ := exists_nat_gt (t / d)
  have hm0 : 0 < (m : ℝ) := lt_trans (div_pos ht hd) hm
  have hpos : 0 < t / (m : ℝ) := div_pos ht hm0
  have hlt : t / (m : ℝ) < d := by
    rw [div_lt_iff₀ hm0, mul_comm d]
    exact (div_lt_iff₀ hd).mp hm
  refine ⟨m, t / (m : ℝ), hpos, ?_, ?_⟩
  · rw [mul_comm, div_mul_cancel₀ _ hm0.ne']
  · apply hpd
    · rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact hlt
    · exact hpos

end GeneratorLimit

end Landau
