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

theorem degree_zero (hf : Hom n k f) : k = 0 → ∃ a : ℝ, f = fun _ => a := by
  induction hf with
  | constant a =>
    intro _
    exact ⟨a, rfl⟩
  | zero k =>
    intro _
    exact ⟨0, rfl⟩
  | add hf hg ihf ihg =>
    intro hk
    obtain ⟨a, ha⟩ := ihf hk
    obtain ⟨b, hb⟩ := ihg hk
    rw [ha, hb]
    exact ⟨a + b, rfl⟩
  | scale c hf ih =>
    intro hk
    obtain ⟨a, ha⟩ := ih hk
    rw [ha]
    exact ⟨c * a, rfl⟩
  | step L hf ih =>
    intro hk
    cases hk

end Harmonics

end Landau
