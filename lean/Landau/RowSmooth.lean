-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Telescope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ}

def RowSupport : Prop := ∀ n : ℕ, 4 ≤ n → ∀ L : List (Row n), FrameList L →
  ∀ᵐ x ∂rowLaw L, x ∈ rowSphere L

def SmoothAverages : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ C : Spectrum, ∀ f : Field n, ContDiff ℝ ∞ f →
    RowSmooth [] (rowMeanOne C f) ∧
      ∀ u ∈ rowSphere ([] : List (Row n)), RowSmooth [u] (rowMean C f u)

theorem assembly_smooth (C : Spectrum) {f : Field n} (hf : ContDiff ℝ ∞ f) (u v : Row n) :
    RowSmooth [u,v] (fun w => f (assemble C u v w)) := by
  have ha : ContDiff ℝ ∞ (fun w => assemble C u v w) := by
    unfold assemble
    fun_prop
  exact ⟨(hf.comp ha).continuous.measurable,(hf.comp ha).contDiffOn⟩

end Landau
