-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

/-- Transport of homogeneity along equalities of the degree and of the function. -/
private theorem hom_cast {d e : ℕ} {s t : Field n} (hd : d = e) (hs : s = t)
    (H : Hom n d s) : Hom n e t := by
  subst hd
  subst hs
  exact H

theorem multiply (hf : Hom n k f) (hg : Hom n j g) : Hom n (k+j) (f*g) := by
  induction hf with
  | constant c =>
    refine hom_cast ?_ ?_ (Hom.scale c hg)
    · omega
    · funext y
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  | zero m =>
    refine hom_cast rfl ?_ (Hom.zero (m+j))
    funext y
    simp only [Pi.zero_apply, Pi.mul_apply, zero_mul]
  | add _ _ ih₁ ih₂ =>
    refine hom_cast rfl ?_ (Hom.add ih₁ ih₂)
    funext y
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  | scale c _ ih =>
    refine hom_cast rfl ?_ (Hom.scale c ih)
    funext y
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  | step L _ ih =>
    refine hom_cast ?_ ?_ (Hom.step L ih)
    · omega
    · funext y
      simp only [Pi.mul_apply]
      ring

end Harmonics

end Landau
