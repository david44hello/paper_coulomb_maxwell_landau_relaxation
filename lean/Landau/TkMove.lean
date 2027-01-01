-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem moving {W Z Y : ℝ → Field n} (hf : MemLp f 2 (πN n))
    (hu : MemLp u 2 (πN n)) (hw : Close W f) (hz : Close Z u)
    (hy : ∀ ε ∈ Ioc (0:ℝ) 1, MemLp (Y ε) 2 (πN n))
    (h0 : ∀ ε ∈ Ioc (0:ℝ) 1, distance (Y ε) (Z ε) ≤ distance (W ε) f)
    (tri : ∀ x y z : Field n, MemLp x 2 (πN n) → MemLp y 2 (πN n) → MemLp z 2 (πN n) →
      distance x z ≤ distance x y + distance y z) :
    Close Y u := by
  refine ⟨hy, ?_⟩
  have hsum : Tendsto (fun ε => distance (W ε) f + distance (Z ε) u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add] using hw.2.add hz.2
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum ?_ ?_
  · exact Filter.Eventually.of_forall fun ε => ENNReal.toReal_nonneg
  · filter_upwards [hI] with ε hε
    calc
      distance (Y ε) u ≤ distance (Y ε) (Z ε) + distance (Z ε) u :=
        tri (Y ε) (Z ε) u (hy ε hε) (hz.1 ε hε) hu
      _ ≤ distance (W ε) f + distance (Z ε) u :=
        add_le_add (h0 ε hε) le_rfl

end TimeStep

end Landau
