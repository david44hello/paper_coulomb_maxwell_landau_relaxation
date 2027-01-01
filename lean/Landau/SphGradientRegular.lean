-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private def gradMap (n : ℕ) : (Gas n →L[ℝ] ℝ) →L[ℝ] Gas n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L i => WithLp.toLp 2 fun k =>
      L (Pi.single i (EuclideanSpace.single k 1))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private lemma grad_regular (hq : ContDiffAt ℝ 2 q x) :
    ContDiffAt ℝ 1 (grad q) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ q) x :=
    hq.fderiv_right (by norm_num)
  have hL : ContDiffAt ℝ 1 (gradMap n) (fderiv ℝ q x) :=
    (gradMap n).contDiff.contDiffAt
  exact hL.comp x hd

private lemma sphereGrad_regular (hq : ContDiffAt ℝ 2 q x) :
    ContDiffAt ℝ 1 (sphereGrad q) x := by
  have hg : ∀ i : Idx n, ContDiffAt ℝ 1 (fun y => grad q y i) x :=
    contDiffAt_pi.mp (grad_regular hq)
  have hp : ∀ i : Idx n, ContDiffAt ℝ 1 (fun y : Gas n => y i) x :=
    contDiffAt_pi.mp
      (show ContDiffAt ℝ 1 (fun y : Gas n => y) x from contDiffAt_id)
  have hs (s : Finset (Idx n)) :
      ContDiffAt ℝ 1 (fun y => ∑ j ∈ s, grad q y j) x ∧
      ContDiffAt ℝ 1
        (fun y : Gas n => ∑ j ∈ s, inner ℝ (y j) (grad q y j)) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiffAt_const, contDiffAt_const⟩
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hinner : ContDiffAt ℝ 1
          (fun y : Gas n => inner ℝ (y i) (grad q y i)) x :=
        ContDiffAt.inner ℝ (hp i) (hg i)
      exact ⟨(hg i).add ih.1, hinner.add ih.2⟩
  have hcount : ContDiffAt ℝ 1
      (fun _ : Gas n => (Count n)⁻¹) x :=
    contDiffAt_const
  have hmean : ContDiffAt ℝ 1
      (fun y => (Count n)⁻¹ • ∑ j, grad q y j) x :=
    hcount.smul (hs Finset.univ).1
  have hrad : ContDiffAt ℝ 1
      (fun y : Gas n =>
        (∑ j, inner ℝ (y j) (grad q y j)) / (3 * Count n)) x := by
    simp only [div_eq_mul_inv]
    have hden : ContDiffAt ℝ 1
        (fun _ : Gas n => (3 * Count n)⁻¹) x :=
      contDiffAt_const
    exact (hs Finset.univ).2.mul hden
  unfold sphereGrad tangentPart center
  apply contDiffAt_pi.mpr
  intro i
  exact ((hg i).sub hmean).sub (hrad.smul (hp i))

theorem current_regular (hc : Continuous q) (hr : Regular q b x) :
    ContDiffAt ℝ 1 (current q b) x := by
  rcases hr with hz | ⟨hq, hb⟩
  · have hzq : ∀ᶠ y in 𝓝 x, b (q y) = 0 :=
      (hc.continuousAt (x := x)).eventually hz
    have hzero : ContDiffAt ℝ 1 (fun _ : Gas n => (0 : Gas n)) x :=
      contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hzq] with y hy
    simp [current, hy]
  · have hq₁ : ContDiffAt ℝ 1 q x := hq.of_le (by norm_num)
    unfold current
    exact (hb.comp x hq₁).smul (sphereGrad_regular hq)

end SphereCalculus

end Landau
