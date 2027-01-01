-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs
public import Landau.MonotoneObjective

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

def distance (f g : Field n) := (eLpNorm (f-g) 2 (πN n)).toReal
def curve (S : Flow n) (f : Field n) (t : ℝ) := pairing (S t f) f

def EVI (Q : Field n → ℝ≥0∞) (S : Flow n) : Prop :=
  ∀ f, MemLp f 2 (πN n) → ∀ h : ℝ, 0 < h → Q (S h f) ≠ ⊤ ∧
    ∀ v, MemLp v 2 (πN n) → Q v ≠ ⊤ →
      distance (S h f) v ^ 2 ≤ distance f v ^ 2 + h * ((Q v).toReal - (Q (S h f)).toReal)

def Choose (Q : Field n → ℝ≥0∞) (J : ℝ → Field n → Field n) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ f, MemLp f 2 (πN n) → Resolves Q h f (J h f)

def Approx (Q : Field n → ℝ≥0∞) (S : Flow n) : Prop :=
  ∀ J, Choose Q J → ∀ f, MemLp f 2 (πN n) → Q f ≠ ⊤ → ∀ h : ℝ, 0 < h →
    ∀ k : ℕ, distance (S (k*h) f) ((J h)^[k] f) ^ 2 ≤ h * (Q f).toReal

def Close (W : ℝ → Field n) (f : Field n) : Prop :=
  (∀ ε ∈ Ioc (0:ℝ) 1, MemLp (W ε) 2 (πN n)) ∧
    Tendsto (fun ε => distance (W ε) f) (𝓝[>] 0) (𝓝 0)

def Bound (A : ℝ → Field n → ℝ≥0∞) (W : ℝ → Field n) (B : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε (W ε) ≠ ⊤ ∧ (A ε (W ε)).toReal ≤ B

def Uniform (U : ℝ → Flow n) (S : Flow n) (f : Field n) : Prop :=
  ∀ T η : ℝ, 0 < T → 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) T,
    distance (U ε s f) (S s f) ≤ η

end TimeStep

end Landau
