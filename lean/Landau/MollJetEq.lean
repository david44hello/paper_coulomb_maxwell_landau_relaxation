-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem jet_eq {u v : Field n} {G : Gas n → Gas n} {k : ℕ}
    (hav : ∀ (L : TraceL2.Jet n →L[ℝ] ℝ) (x : Gas n),
      L (avg k (fun y => (u y,G y)) x) =
        ∫ y, kernel n k (x-y) * L (u y, G y) ∂flatVol n)
    (hv : ∀ x, v x = ∫ y, kernel n k (x-y) * u y ∂flatVol n)
    (hd : ∀ x i j, grad v x i j = ∫ y, kernel n k (x-y) * G y i j ∂flatVol n) :
    ∀ x, avg k (fun y => (u y,G y)) x = (v x, grad v x) := by
  intro x
  apply Prod.ext
  · exact (hav (ContinuousLinearMap.fst ℝ ℝ (Gas n)) x).trans (hv x).symm
  · funext i
    apply PiLp.ext
    intro j
    let l : TraceL2.Jet n →ₗ[ℝ] ℝ :=
      { toFun := fun p => p.2 i j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let L : TraceL2.Jet n →L[ℝ] ℝ :=
      { toLinearMap := l
        cont := l.continuous_of_finiteDimensional }
    exact (hav L x).trans (hd x i j).symm

end Mollify

end Landau
