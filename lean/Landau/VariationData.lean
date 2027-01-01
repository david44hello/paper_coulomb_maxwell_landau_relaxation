-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ}

abbrev Frame3 := OrthonormalBasis (Fin 3) ℝ V

def Spectral (M : Forms3 n) (x : Gas n) (e : Frame3) (d : Fin 3 → ℝ) : Prop :=
  Antitone d ∧ ∀ i w, M x (e i) w = d i * inner ℝ (e i) w

def entry (M : Forms3 n) (e : Frame3) (i j : Fin 3) : Field n :=
  fun x => M x (e i) (e j)

/-- The lower two by two minor of the shifted matrix. -/
def minor (b c h : Field n) (x : Gas n) (t : ℝ) :=
  (t - b x) * (t - c x) - h x ^ 2

/-- Scalar Schur equation at the first coordinate, valid when the minor is nonzero. -/
def schur (a b c r s h : Field n) (p : Gas n × ℝ) :=
  p.2 - (a p.1 +
    r p.1 * r p.1 * ((p.2 - c p.1) / minor b c h p.1 p.2) +
    s p.1 * s p.1 * ((p.2 - b p.1) / minor b c h p.1 p.2) +
    r p.1 * s p.1 * ((2 * h p.1) / minor b c h p.1 p.2))

def CharIdentity (a b c r s h L : Field n) : Prop :=
  ∀ x, (L x - a x) * minor b c h x (L x) =
    r x ^ 2 * (L x - c x) + s x ^ 2 * (L x - b x) + 2 * r x * s x * h x

end Variation

end Landau
