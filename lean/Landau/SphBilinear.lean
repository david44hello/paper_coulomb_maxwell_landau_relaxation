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

theorem sum_square (B : Bil n)
    (hv : ∑ i, dot (w i) x • w i = x)
    (hm : ∑ i, dot (w i) x * dot (w i) x = 3 * Count n) :
    squareSum w x B = 2 * ((3 * Count n) * diagSum w B - B x x) := by
  let a : ι → ℝ := fun i => dot (w i) x
  let z : ι → Gas n := fun i => a i • w i
  have hz : (∑ i, z i) = x := hv
  have ha : (∑ i, a i * a i) = 3 * Count n := hm
  have hdiag : (∑ i, ∑ j, a i * a i * B (w j) (w j)) =
      (3 * Count n) * diagSum w B := by
    rw [← ha]
    unfold diagSum
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  let ev : (Gas n →L[ℝ] ℝ) →+ ℝ :=
    { toFun := fun L => L x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmix : (∑ i, ∑ j, B (z i) (z j)) = B x x := by
    calc
      _ = ∑ i, B (z i) (∑ j, z j) := by
        simp only [map_sum]
      _ = ∑ i, B (z i) x := by rw [hz]
      _ = B (∑ i, z i) x := by
        rw [map_sum]
        change (∑ i, ev (B (z i))) = ev (∑ i, B (z i))
        rw [map_sum]
      _ = B x x := by rw [hz]
  let F : ι → ι → ℝ := fun i j =>
    a i * a i * B (w j) (w j) - B (z i) (z j)
  have hF : (∑ i, ∑ j, F i j) =
      (3 * Count n) * diagSum w B - B x x := by
    simp only [F, Finset.sum_sub_distrib, hdiag, hmix]
  have hswap : (∑ i, ∑ j, F j i) = (∑ i, ∑ j, F i j) := by
    rw [Finset.sum_comm]
  have hw (i j : ι) :
      wedge (w i) (w j) x = a i • w j - a j • w i := by
    rfl
  have hsub (L M : Gas n →L[ℝ] ℝ) (y : Gas n) :
      (L - M) y = L y - M y := by
    rfl
  have hsmul (t : ℝ) (L : Gas n →L[ℝ] ℝ) (y : Gas n) :
      (t • L) y = t * L y := by
    rfl
  have hexp (i j : ι) :
      B (wedge (w i) (w j) x) (wedge (w i) (w j) x) =
        F i j + F j i := by
    rw [hw i j]
    simp only [F, z, map_sub, map_smul, hsub, hsmul, smul_eq_mul]
    ring
  simp only [squareSum, hexp, Finset.sum_add_distrib]
  rw [hswap, hF, two_mul]

end SphereCalculus

end Landau
