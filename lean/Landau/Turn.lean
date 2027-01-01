-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

abbrev Flat (n : ℕ) := PiLp 2 (fun _ : Idx n => V)

def axis (k : Fin 3) : V := EuclideanSpace.single k 1

/-- Rotation by angle t about a coordinate axis. -/
def spin (k : Fin 3) (t : ℝ) (v : V) : V :=
  cos t • v + sin t • cross (axis k) v + ((1-cos t) * v k) • axis k

variable {n : ℕ}

def pushPair (i j : Idx n) (v : V) : Gas n :=
  Pi.single i v - Pi.single j v

/-- Angular speed two cancels the factor one half in the relative coordinate. -/
def turn (i j : Idx n) (k : Fin 3) (t : ℝ) (x : Gas n) : Gas n :=
  x + pushPair i j ((1/2 : ℝ) • (spin k (2*t) (x i - x j) - (x i - x j)))

def pairDirection (i j : Idx n) (k : Fin 3) (x : Gas n) : Gas n :=
  pushPair i j (cross (axis k) (x i - x j))

open scoped ContDiff in
def IBP (n : ℕ) : Prop :=
  ∀ (u v : Field n), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    ∀ (i j : Idx n) (k : Fin 3), (∫ x, rotation u i j x k * v x ∂πN n) =
      -(∫ x, u x * rotation v i j x k ∂πN n)

end Landau
