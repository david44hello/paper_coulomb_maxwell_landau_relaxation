-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.FluxMeas
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem full_angular_integral {u : Field n} (hu : ContDiff ℝ ∞ u) (γ : ℝ) (he : 0 < ε) :
    Integrable (fullAngular γ ε u) (πN n) ∧
    (∫ x, fullAngular γ ε u x ∂πN n) =
      ∑ i, ∑ j, ∫ x, softCoeff γ ε i j x * ‖rotation u i j x‖ ^ 2 ∂πN n := by
  let F : Idx n → Idx n → Field n :=
    fun i j x => softCoeff γ ε i j x * ‖rotation u i j x‖ ^ 2
  have hF (i j : Idx n) : Continuous (F i j) := by
    exact (coeff_smooth γ he i j).1.continuous.mul
      ((rotation_cont hu i j).norm.pow 2)
  have hrow (i : Idx n) : Continuous (fun x => ∑ j, F i j x) := by
    apply continuous_finsetSum
    intro j _
    exact hF i j
  have hfull : Continuous (fullAngular γ ε u) := by
    change Continuous (fun x => ∑ i, ∑ j, F i j x)
    apply continuous_finsetSum
    intro i _
    exact hrow i
  have hint {f : Field n} (hf : Continuous f) : Integrable f (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hf 1)
  refine ⟨hint hfull, ?_⟩
  change (∫ x, ∑ i, ∑ j, F i j x ∂πN n) =
    ∑ i, ∑ j, ∫ x, F i j x ∂πN n
  calc
    _ = ∑ i, ∫ x, ∑ j, F i j x ∂πN n := by
      apply integral_finsetSum
      intro i _
      exact hint (hrow i)
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      apply integral_finsetSum
      intro j _
      exact hint (hF i j)

end Soft

end Landau
