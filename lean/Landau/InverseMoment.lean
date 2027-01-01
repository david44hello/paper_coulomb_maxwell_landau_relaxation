-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NormalCenter
public import Landau.NormalInverse
public import Landau.PairNormal
public import Landau.ShellInverse
public import Landau.GeneratorPass

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Inverse pair distance on a centered shell, including small shells. -/
theorem pair_inverse {i j : Idx n} (hij : i ≠ j) :
    MemLp (fun x : Gas n => ‖x i - x j‖⁻¹) 2 (πN n) :=
  pair_inverse_transfer i j (normal_energy_mem n)
    (normal_pair_mem i j hij normal_inverse_moment)

/-- L² convergence of the regularized radial drift, including the Coulomb endpoint. -/
theorem radial_convergence {γ : ℝ} (hγ : -3 ≤ γ) (hg : γ ≤ 0)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) :
    Tendsto (fun ε => eLpNorm (drift (n := n) γ ε φ - drift γ 0 φ) 2 (πN n))
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  generator_pass hγ hg (fun _ _ hij => pair_inverse hij) hc

end Landau
