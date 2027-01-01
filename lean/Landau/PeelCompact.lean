-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.NormalDensity
public import Landau.PeelChain

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma continuous_fill_pair (r : Frame A k) :
    Continuous (fun z : Data A × Gas k => fill r z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ A
  · simp only [fill, dif_pos hi]
    fun_prop
  · simp only [fill, dif_neg hi, offset, variance, used, observed, div_eq_mul_inv]
    fun_prop

private lemma compact_data_cube {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (cube (I := ↥A) R) := by
  have he : cube (I := ↥A) R = Metric.closedBall (0 : Data A) R := by
    ext a
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hR).symm
  rw [he]
  exact isCompact_closedBall _ _

theorem Frame.fill_bound (r : Frame A k) (hu : Continuous u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ cube (√(3 * Count n)), ∀ y ∈ shell k, u (fill r a y) ^ 2 ≤ M := by
  have hc : IsCompact (cube (I := ↥A) (√(3 * Count n))) :=
    compact_data_cube (A := A) (Real.sqrt_nonneg _)
  have hf : Continuous (fun z : Data A × Gas k => u (fill r z.1 z.2) ^ 2) :=
    (hu.comp (continuous_fill_pair r)).pow 2
  obtain ⟨M, hM⟩ := ((hc.prod (shell_compact k)).image hf).bddAbove
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro a ha y hy
  apply le_trans _ (le_max_right 0 M)
  apply hM
  exact ⟨(a, y), ⟨ha, hy⟩, rfl⟩

end Peel

end Landau
