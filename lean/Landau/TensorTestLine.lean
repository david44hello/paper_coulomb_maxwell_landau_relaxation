-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Tensor

variable {n : ℕ} {f : V → ℝ} {g : V → V} {R : ℝ} {φ : Field n}

theorem test_line (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (x : Gas n) (i : Idx n) :
    let q := fun t : V => φ (Function.update x i t)
    ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
      ∀ t z : V, fderiv ℝ q t z = fderiv ℝ φ (Function.update x i t) (Pi.single i z) := by
  let l : V →ₗ[ℝ] Gas n :=
    { toFun := fun z => Pi.single i z
      map_add' := by
        intro a b
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne hj]
      map_smul' := by
        intro a b
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne hj] }
  let L : V →L[ℝ] Gas n := l.toContinuousLinearMap
  have hL (z : V) : L z = Pi.single i z := rfl
  let u : V → Gas n := fun t => Function.update x i t
  have hu : u = fun t => Function.update x i (0 : V) + L t := by
    funext t j
    rw [Pi.add_apply, hL]
    by_cases hj : j = i
    · subst j
      simp [u]
    · simp [u, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  change ContDiff ℝ ∞ (φ ∘ u) ∧ HasCompactSupport (φ ∘ u) ∧
    ∀ t z : V, fderiv ℝ (φ ∘ u) t z = fderiv ℝ φ (u t) (Pi.single i z)
  refine ⟨hs.comp ?_, ?_, ?_⟩
  · rw [hu]
    exact contDiff_const.add L.contDiff
  · have hk : IsCompact (tsupport φ) := hc
    have hp : IsCompact ((fun y : Gas n => y i) '' tsupport φ) :=
      hk.image (continuous_apply i)
    change IsCompact (closure (Function.support (φ ∘ u)))
    apply hp.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hp.isClosed
    intro t ht
    refine ⟨u t, subset_closure (show u t ∈ Function.support φ from ht), ?_⟩
    simp [u]
  · intro t z
    have du : HasFDerivAt u L t := by
      rw [hu]
      exact L.hasFDerivAt.const_add (Function.update x i (0 : V))
    have dp : DifferentiableAt ℝ φ (u t) :=
      hs.differentiable (by simp) (u t)
    exact congrArg (fun A : V →L[ℝ] ℝ => A z)
      (dp.hasFDerivAt.comp t du).fderiv

end Tensor

end Landau
