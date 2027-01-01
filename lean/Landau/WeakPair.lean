-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WeakCore
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace EnergyProof
variable {n : ℕ} {Y : Directions n} {w : Coeffs n}

theorem summand (data : SquareData Y w) (skew : SkewOne Y)
    {f g : Field n} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (i j : Idx n) (k : Fin 3) :
    (∫ x, w i j x * along (Y i j k) (along (Y i j k) f) x * g x ∂πN n) =
      -(∫ x, w i j x * along (Y i j k) f x * along (Y i j k) g x ∂πN n) := by
  let u : Field n := along (Y i j k) f
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num)
  have hY : ContDiff ℝ 1 (Y i j k) :=
    (data.smooth i j k).of_le (by simp)
  have hu : ContDiff ℝ 1 u :=
    hdf.clm_apply hY
  have hw : ContDiff ℝ 1 (w i j) :=
    (data.weight i j).1.of_le (by simp)
  have hg₁ : ContDiff ℝ 1 g :=
    hg
  have hprod (x : Gas n) :
      along (Y i j k) (fun y => w i j y * u y) x =
        w i j x * along (Y i j k) u x := by
    have hzero : fderiv ℝ (w i j) x (Y i j k x) = 0 :=
      data.conserved i j k x
    have hp := ((hw.differentiable (by simp) x).hasFDerivAt.mul
      (hu.differentiable (by simp) x).hasFDerivAt).fderiv
    have heval := congrArg (fun L : Gas n →L[ℝ] ℝ => L (Y i j k x)) hp
    simp [hzero, smul_eq_mul] at heval
    exact heval
  have h := skew (fun x => w i j x * u x) g (hw.mul hu) hg₁ i j k
  simp only [hprod] at h
  exact h

end EnergyProof

end Landau
