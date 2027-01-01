-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelChain

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

open Peel

def size (R : ℝ) := volume.real (Metric.closedBall (0:V) R)

def row (i : I) (u : (I → V) → ℝ) (x : I → V) :=
  ∫ t : V, u (Function.update x i t)

def collapse (R : ℝ) (i : I) (u : (I → V) → ℝ) (x : I → V) :=
  (cube R).indicator (fun y => row i u y / size R) x

def ratio (i : I) (u : (I → V) → ℝ) (x : I → V) :=
  u x / row i u x

structure Window (R b B : ℝ) (u : (I → V) → ℝ) : Prop where
  positive : 0 < R
  lower : 0 < b
  meas : Measurable u
  bounded : ∀ x ∈ cube R, u x ∈ Icc b B
  vanish : ∀ x ∉ cube R, u x = 0

def Depends (R : ℝ) (S : Finset I) (u : (I → V) → ℝ) : Prop :=
  ∀ x ∈ cube R, ∀ y ∈ cube R, (∀ i ∈ S, x i = y i) → u x = u y

def Valid (R b B : ℝ) (i : I) (q : (I → V) → ℝ) : Prop :=
  Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∀ x, q x ≤ B/(b*size R)) ∧
    ∀ x, Integrable (fun t : V => q (Function.update x i t)) volume ∧
      (∫ t : V, q (Function.update x i t)) ≤ 1

end Factorization

end Landau
