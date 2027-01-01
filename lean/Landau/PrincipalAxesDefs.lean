-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleAxes

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

def gram (x : Gas n) (z : V) : V :=
  ∑ i, inner ℝ z (x i) • x i

def probe : V := WithLp.toLp 2 (fun _ => (1 : ℝ))

def triple (u v w : V) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

def witness (x : Gas n) : ℝ :=
  let u := gram x probe
  let v := gram x u
  triple u v (gram x v)

def drawing (x y : Gas n) (t : ℝ) : Gas n := (1-t) • x + t • y

end PrincipalAxes

end Landau
