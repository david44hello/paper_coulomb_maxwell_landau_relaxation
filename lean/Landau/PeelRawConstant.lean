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

theorem rawH_mul {c : ℝ} (hc : 0 ≤ c) (hf : Integrable f (πN n))
    (hn : ∀ x, 0 ≤ f x) (hh : FiniteH (πN n) f) :
    rawH (fun x => c * f x) = c * rawH f := by
  have hscale (t : ℝ) (ht : 0 ≤ t) :
      c * t * log (c * t) = c * (t * log t) + (c * log c) * t := by
    rcases hc.eq_or_lt with hc0 | hcpos
    · simp [← hc0]
    rcases ht.eq_or_lt with ht0 | htpos
    · simp [← ht0]
    rw [Real.log_mul hcpos.ne' htpos.ne']
    ring
  have hH : H (πN n) (fun x => c * f x) =
      c * H (πN n) f + (c * log c) * (∫ x, f x ∂πN n) := by
    unfold H
    unfold FiniteH at hh
    calc
      _ = ∫ x, c * (f x * log (f x)) + (c * log c) * f x ∂πN n := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => hscale (f x) (hn x)
      _ = _ := by
        rw [integral_add (hh.const_mul c) (hf.const_mul (c * log c)),
          integral_const_mul, integral_const_mul]
  have hm : 0 ≤ ∫ x, f x ∂πN n := integral_nonneg hn
  have hmass : (∫ x, c * f x ∂πN n) = c * (∫ x, f x ∂πN n) := by
    rw [integral_const_mul]
  unfold rawH
  rw [hH, hmass, hscale _ hm]
  ring

end Peel

end Landau
