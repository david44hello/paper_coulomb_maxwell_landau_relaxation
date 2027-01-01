-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftPrice
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {A B b : ℝ}

/-- The only time-dependent estimate needed after the pair argument. -/
def stepLaw (γ k : ℝ) (G : ℝ → ℝ → ℝ) :=
  ∀ T : ℝ, 0 < T → ∀ H : ℝ, 0 ≤ H →
    ∃ σ Λ A b : ℝ, 0 ≤ A ∧ 0 < b ∧ pairLaw γ k σ Λ A ((2*T)⁻¹) b ∧
      2*(A*T + b*H) ≤ G T H

/-- A single bounded test on a trajectory with finite initial L² norm. -/
def pathEstimate (γ k : ℝ) (G : ℝ → ℝ → ℝ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ S : Flow n, Canonical γ S →
    ∀ φ, testPower k φ → ∀ u : Field n, Density (πN n) u → FiniteH (πN n) u →
      MemLp u 2 (πN n) → ∀ T : ℝ, 0 < T →
        pairing (S T u) (radial φ) ≤
          2 * pairing u (radial φ) + G T (h (πN n) u)

theorem linear_price {C T : ℝ} (hc : 0 < C) (ht : 0 < T)
    (hbound : ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ n, 2 ≤ n → ∀ x ∈ shell n,
      totalQ (farQ γ ε σ Λ φ) x ≤ C ∧
      totalQ (nearQ γ ε σ Λ φ) x ≤ C * levelMoment k x) :
    pairLaw γ k σ Λ C ((2*T)⁻¹) (2*C*T) := by
  intro φ hφ ε he n hn x hx
  obtain ⟨hd,ht'⟩ := hbound φ hφ ε he n hn x hx
  rw [total_paid]
  exact scalar_price ht hc hd ht'

theorem critical_cost {C T q R : ℝ} (hc : 0 < C) (ht : 0 < T) (hl : 0 < Λ)
    (hr : C * Λ^(-α) * R^(q-k) * T ≤ 1/4)
    (hbound : ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ n, 2 ≤ n → ∀ x ∈ shell n,
      totalQ (farQ γ ε σ Λ φ) x ≤ C +
        C * Λ^(-α) * (4*R^(q-1) + R^(q-k)*levelMoment k x) ∧
      totalQ (nearQ γ ε σ Λ φ) x ≤ C * Λ^(2-α) * levelMoment k x) :
    pairLaw γ k σ Λ (C + 4*C*Λ^(-α)*R^(q-1)) ((2*T)⁻¹) (4*C*Λ^(2-α)*T) := by
  intro φ hφ ε he n hn x hx
  obtain ⟨hd,ht'⟩ := hbound φ hφ ε he n hn x hx
  rw [total_paid]
  exact critical_price ht hc hl (level_nonneg k x) hd ht' hr

end Soft

end Landau
