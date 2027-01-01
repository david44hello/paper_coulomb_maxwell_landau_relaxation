-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels
public import Landau.PancakeScale
public import Landau.Turn
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

def pole (R : ℝ) : V := R • axis 0

def slab (R δ a : ℝ) : Set V :=
  {v | ‖v - pole R‖ ≤ 2*δ ∧ |v 0 - R| ≤ 2*a*δ}

def innerBox (R δ a : ℝ) : Set V :=
  {v | |v 0 - R| ≤ a*δ/2 ∧ |v 1| ≤ δ/2 ∧ |v 2| ≤ δ/2}

def blob (ψ : ℝ → ℝ) (R δ a : ℝ) (v : V) :=
  ψ (‖v - pole R‖^2 / δ^2) * ψ ((v 0 - R)^2/(a*δ)^2)

def packet (A : Finset (Idx n)) (f : V → ℝ) (x : Gas n) :=
  ∏ i ∈ A, f (x i)

def residue (A : Finset (Idx n)) (f : V → ℝ) (i : Idx n) (x : Gas n) :=
  (packet (A.erase i) f x)^2

structure Regime (R δ a : ℝ) : Prop where
  large : 100 ≤ R
  thin : 0 < δ
  scale : R*δ ≤ a
  aspect : a ≤ 1/4

structure Profile (R δ a : ℝ) (f : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  range : ∀ v, f v ∈ Icc (0:ℝ) 1
  core : ∀ v ∈ innerBox R δ a, f v = 1
  outside : ∀ v ∉ slab R δ a, f v = 0
  slope : ∀ v w, |fderiv ℝ f v w| ≤ 32/(a*δ)*‖w‖

structure Group (R : ℝ) (A : Finset (Idx n)) : Prop where
  large : 64 * R^2 ≤ Count n
  pair : 2 ≤ A.card
  lower : Count n ≤ 64*R^2*A.card
  upper : 32*R^2*A.card ≤ Count n

def singular (α ε : ℝ) (v w : V) :=
  (‖v-w‖^2 + ε)^(-α/2)

def changeQ (α ε k : ℝ) (v w : V) :=
  pairQ (-2-α) ε (fun s => s^k) v w

def average (u : Field n) (x : Gas n) :=
  (∑ e : Equiv.Perm (Idx n), (u (x ∘ e))^2) / Fintype.card (Equiv.Perm (Idx n))

def mix (u : Field n) (p : ℝ) (x : Gas n) :=
  (1-p) + p * average u x

def meanPower (k : ℝ) (x : Gas n) :=
  (∑ i, ‖x i‖^(2*k)) / Count n

def normMass (u : Field n) := (∫ x, u x ^ 2 ∂πN n)

def shellTest (u v : Field n) := (∫ x, u x ^ 2 * v x ∂πN n)

def scaleRoot (u : Field n) (Z : ℝ) (x : Gas n) := (√Z)⁻¹ * u x

end Cluster

end Landau
