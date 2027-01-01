-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormDissipation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace ClosureForm

variable {n : ℕ}

/-- Algebraic requirements on a core before relaxation in L². -/
structure PreEnergy (q : Field n → ℝ≥0∞) : Prop where
  finite : ∀ f, ContDiff ℝ ∞ f → q f ≠ ⊤
  constants : q (fun _ => 1) = 0
  scale : ∀ f, ContDiff ℝ ∞ f → ∀ a : ℝ, q (a • f) = ENNReal.ofReal (a^2) * q f
  parallelogram : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    q (f+g) + q (f-g) = 2 * q f + 2 * q g
  markov : ∀ f, ContDiff ℝ ∞ f → ∀ T : ℝ → ℝ, ContDiff ℝ ∞ T →
    T 0 = 0 → LipschitzWith 1 T → q (T ∘ f) ≤ q f

def Recovers (q : Field n → ℝ≥0∞) (f : Field n) (u : ℕ → Field n) : Prop :=
  (∀ k, ContDiff ℝ ∞ (u k)) ∧
    Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0) ∧
    Tendsto (fun k => q (u k)) atTop (𝓝 (relaxedForm q f))

def Recovery (q : Field n → ℝ≥0∞) : Prop :=
  ∀ f, MemLp f 2 (πN n) → relaxedForm q f ≠ ⊤ → ∃ u, Recovers q f u

def Nearby (q : Field n → ℝ≥0∞) : Prop :=
  ∀ f, MemLp f 2 (πN n) → ∀ r : ℝ≥0∞, relaxedForm q f < r →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ v, ContDiff ℝ ∞ v ∧ eLpNorm (v-f) 2 (πN n) < ε ∧ q v < r

def ParaUpper (Q : Field n → ℝ≥0∞) : Prop :=
  ∀ f g, MemLp f 2 (πN n) → MemLp g 2 (πN n) →
    Q (f+g) + Q (f-g) ≤ 2 * Q f + 2 * Q g

end ClosureForm

end Landau
