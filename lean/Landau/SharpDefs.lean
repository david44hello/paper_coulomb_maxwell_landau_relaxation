-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

def annulus (b d : ℝ) := {v : V | b ≤ ‖v‖^2 ∧ ‖v‖^2 < d}
def band (N : ℝ) := annulus (2*N) (2*N+5)
def core (N : ℝ) := annulus (2*N+1) (2*N+3)
def hit (n : ℕ) := {x : Gas n | ∃ i, x i ∈ band (Count n)}
def cut (ψ : ℝ → ℝ) (N s : ℝ) := ψ (2*N+2-s) * ψ (s-2*N-2)
def bump (ψ : ℝ → ℝ) (N : ℝ) (v : V) := cut ψ N (‖v‖^2)
def cap (ψ : ℝ → ℝ) (n : ℕ) (x : Gas n) := bump ψ (Count n) (x 0)
def area (n : ℕ) := (πN n).real {x | x 0 ∈ band (Count n)}
def densAt (n : ℕ) (s : ℝ) :=
  exp (Peel.base (Count n) (Count n-1) 3 + (Peel.dim n-5)/2 *
      log (1 - (s + s/(Count n-1))/(3 * Count n)))

end Sharp

end Landau
