-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelBulkMeasure
public import Landau.MarkTailData
public import Landau.TicketMeasCharge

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

theorem sum_slow_int (hc : MarkCut L ψ) (hu : ContDiff ℝ ∞ u)
    (hd : Density (πN n) (squareData u))
    (hpoint : ∀ x ∈ shell n, (∑ A, slowCharge u ψ A x) ≤
      162 * L ^ (|γ|/2) * fullCharge γ (rotation u) x +
      24 * Count n * (markTail L x * squareData u x)) :
    (∑ A, slowD u ψ A) ≤
      162 * L ^ (|γ|/2) * (Count n * markD γ (rotation u)) +
      24 * Count n * markT L (squareData u) := by
  have hslow (J : Finset (Idx n)) :
      Integrable (slowCharge u ψ J) (πN n) :=
    (bulk_integrals hc hu (zero_factor J)).1.2
  have hsum : Integrable (fun x => ∑ J, slowCharge u ψ J x) (πN n) := by
    apply integrable_finsetSum
    exact fun J _ => hslow J
  have hfull := (charge_integrable γ hu Finset.univ).2
  have htail := mark_tail_integrable L hd
  have h₁ := hfull.const_mul (162 * L ^ (|γ|/2))
  have h₂ := htail.const_mul (24 * Count n)
  have hN : Count n ≠ 0 := by
    unfold Count
    positivity
  have hD : Count n * markD γ (rotation u) =
      ∫ x, fullCharge γ (rotation u) x ∂πN n := by
    unfold markD
    exact mul_div_cancel₀ _ hN
  rw [hD, markT]
  calc
    (∑ A, slowD u ψ A) =
        ∫ x, ∑ A, slowCharge u ψ A x ∂πN n := by
      unfold slowD
      symm
      apply integral_finsetSum
      exact fun J _ => hslow J
    _ ≤ ∫ x, 162 * L ^ (|γ|/2) * fullCharge γ (rotation u) x +
        24 * Count n * (markTail L x * squareData u x) ∂πN n := by
      apply integral_mono_ae hsum (h₁.add h₂)
      filter_upwards [gas_shell n] with x hx
      exact hpoint x hx
    _ = _ := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]

end Peel

end Landau
