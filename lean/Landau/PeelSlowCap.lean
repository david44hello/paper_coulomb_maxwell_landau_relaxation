-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms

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

theorem mark_slope_sq (hc : MarkCut L ψ) (hl : 48 ≤ L) (s : ℝ) :
    (2 * deriv ψ s)^2 * s ≤ (if L < s then s else 0) := by
  by_cases hs : L < s
  · rw [if_pos hs]
    have hL : 0 < L := by linarith
    have hd : |deriv ψ s| ≤ 1 / 2 := by
      apply (hc.slope s).trans
      rw [div_le_iff₀ hL]
      linarith
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    have hsq : (2 * deriv ψ s)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * deriv ψ s by linarith)
        (show 0 ≤ 1 + 2 * deriv ψ s by linarith)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsq (show 0 ≤ s by linarith)
  · have hmax : IsLocalMax ψ s := by
      show ∀ᶠ t in 𝓝 s, ψ t ≤ ψ s
      apply Eventually.of_forall
      intro t
      rw [hc.one s (le_of_not_gt hs)]
      exact (hc.between t).2
    rw [if_neg hs, hmax.deriv_eq_zero]
    simp

end Peel

end Landau
