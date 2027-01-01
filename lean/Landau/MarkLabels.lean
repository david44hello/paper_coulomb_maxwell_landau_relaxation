-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MaskEnergy
public import Landau.CoinEntropy
public import Landau.MasterReal

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def maskWeight (p : ℝ → ℝ) (J : Finset (Idx n)) (x : Gas n) : ℝ :=
  ∏ i, if i ∈ J then 1 - p (‖x i‖^2) else p (‖x i‖^2)

def markEnergy (J : Finset (Idx n)) (x : Gas n) : ℝ :=
  ∑ i ∈ J, ‖x i‖ ^ 2

def admissible (J : Finset (Idx n)) : Set (Gas n) :=
  {x | markEnergy J x ≤ 3/2*Count n}

def sector (F : Field n) (p : ℝ → ℝ) (J : Finset (Idx n)) (x : Gas n) :=
  (admissible J).indicator (fun v => F v * maskWeight p J v) x

def markTail (L : ℝ) (x : Gas n) :=
  ∑ i, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0

open scoped ContDiff in
structure MarkCut (L : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  between : ∀ s, ψ s ∈ Icc (0:ℝ) 1
  one : ∀ s, s ≤ L → ψ s = 1
  zero : ∀ s, 2*L ≤ s → ψ s = 0
  slope : ∀ s, |deriv ψ s| ≤ 2/L

def slowMask (ψ : ℝ → ℝ) (J : Finset (Idx n)) (x : Gas n) :=
  ∏ i ∈ Jᶜ, ψ (‖x i‖^2)

def markCost (L : ℝ) (F : Field n) (i : Idx n) (x : Gas n) :=
  if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 * F x else 0

end Landau
