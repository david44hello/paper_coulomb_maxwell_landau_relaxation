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

private theorem hom_differentiable {m l : ℕ} {q : Field m} (hq : Hom m l q) :
    Differentiable ℝ q := by
  induction hq with
  | constant c => exact differentiable_const c
  | zero i => exact differentiable_const (0 : ℝ)
  | add _ _ ihq ihr => exact ihq.add ihr
  | scale c _ ih => exact ih.const_smul c
  | step L _ ih =>
    have hm := (ContinuousLinearMap.differentiable L).mul ih
    exact hm

private theorem slope_constant {m : ℕ} (c : ℝ) (z : Gas m) :
    slopeAt (fun _ : Gas m => c) z = 0 := by
  funext y
  have hd := (hasFDerivAt_const (𝕜 := ℝ) c y).fderiv
  have he := congrArg (fun A : Gas m →L[ℝ] ℝ => A z) hd
  exact he

private theorem slope_zero {m : ℕ} (z : Gas m) :
    slopeAt (0 : Field m) z = 0 :=
  slope_constant (0 : ℝ) z

private theorem slope_add {m : ℕ} {q r : Field m} (hq : Differentiable ℝ q)
    (hr : Differentiable ℝ r) (z : Gas m) :
    slopeAt (q + r) z = slopeAt q z + slopeAt r z := by
  funext y
  have hd := ((hq y).hasFDerivAt.add (hr y).hasFDerivAt).fderiv
  have he := congrArg (fun A : Gas m →L[ℝ] ℝ => A z) hd
  exact he

private theorem slope_scale {m : ℕ} {q : Field m} (hq : Differentiable ℝ q)
    (c : ℝ) (z : Gas m) :
    slopeAt (c • q) z = c • slopeAt q z := by
  funext y
  have hd := ((hq y).hasFDerivAt.const_smul c).fderiv
  have he := congrArg (fun A : Gas m →L[ℝ] ℝ => A z) hd
  exact he

private theorem slope_step {m : ℕ} {q : Field m} (hq : Differentiable ℝ q)
    (L : Gas m →L[ℝ] ℝ) (z : Gas m) :
    slopeAt (fun y => L y * q y) z =
      L z • q + (fun y => L y * slopeAt q z y) := by
  funext y
  have hd := ((ContinuousLinearMap.hasFDerivAt L (x := y)).mul
    (hq y).hasFDerivAt).fderiv
  have he := congrArg (fun A : Gas m →L[ℝ] ℝ => A z) hd
  have h1 : slopeAt (fun y => L y * q y) z y =
      L y * slopeAt q z y + q y * L z := he
  have h2 : L y * slopeAt q z y + q y * L z =
      L z * q y + L y * slopeAt q z y := by ring
  exact h1.trans h2

theorem lower (hs : ∀ {l} {p : Field n}, Hom n l p → ContDiff ℝ ∞ p)
    (hf : Hom n k f) (z : Gas n) :
    Hom n (k-1) (slopeAt f z) ∧ (k = 0 → slopeAt f z = 0) := by
  induction hf with
  | constant c =>
    have h0 := slope_constant c z
    refine ⟨?_, fun _ => h0⟩
    rw [h0]
    exact Hom.zero _
  | zero i =>
    have h0 := slope_zero z
    refine ⟨?_, fun _ => h0⟩
    rw [h0]
    exact Hom.zero _
  | add hq hr ihq ihr =>
    have h0 := slope_add (hom_differentiable hq) (hom_differentiable hr) z
    refine ⟨?_, fun hk => ?_⟩
    · rw [h0]
      exact Hom.add ihq.1 ihr.1
    · rw [h0, ihq.2 hk, ihr.2 hk, add_zero]
  | scale c hq ih =>
    have h0 := slope_scale (hom_differentiable hq) c z
    refine ⟨?_, fun hk => ?_⟩
    · rw [h0]
      exact Hom.scale c ih.1
    · rw [h0, ih.2 hk, smul_zero]
  | @step i q L hq ih =>
    have h0 := slope_step (hom_differentiable hq) L z
    have hrest : Hom n i (fun y => L y * slopeAt q z y) := by
      cases i with
      | zero =>
        have hz : (fun y => L y * slopeAt q z y) = (0 : Field n) := by
          funext y
          have h1 : slopeAt q z y = 0 := congrFun (ih.2 rfl) y
          exact (congrArg (fun t : ℝ => L y * t) h1).trans (mul_zero _)
        rw [hz]
        exact Hom.zero _
      | succ j =>
        have h1 : Hom n j (slopeAt q z) := ih.1
        exact Hom.step L h1
    have hmain : Hom n i (slopeAt (fun y => L y * q y) z) := by
      rw [h0]
      exact Hom.add (Hom.scale (L z) hq) hrest
    exact ⟨hmain, fun hk => absurd hk (Nat.succ_ne_zero i)⟩

end Harmonics

end Landau
