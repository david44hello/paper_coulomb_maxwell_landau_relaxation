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

private lemma continuous_twice_along {Z : Gas n → Gas n}
    (hZ : ContDiff ℝ ∞ Z) {f : Field n} (hf : ContDiff ℝ 2 f) :
    Continuous (along Z (along Z f)) := by
  have hZ₁ : ContDiff ℝ 1 Z := hZ.of_le (by simp)
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := by
    apply hf.fderiv_right
    norm_num
  have h₁ : ContDiff ℝ 1 (along Z f) := hd.clm_apply hZ₁
  have hd₁ : ContDiff ℝ 0 (fderiv ℝ (along Z f)) := by
    apply h₁.fderiv_right
    simp
  exact hd₁.continuous.clm_apply hZ.continuous

private lemma integral_test_sum {ι : Type} [Fintype ι]
    (F : ι → Field n) (hF : ∀ i, Continuous (F i))
    {g : Field n} (hg : Continuous g) :
    (∫ x, (∑ i, F i x) * g x ∂πN n) =
      ∑ i, ∫ x, F i x * g x ∂πN n := by
  simp only [Finset.sum_mul]
  apply integral_finsetSum
  intro i _
  exact memLp_one_iff_integrable.mp (shell_bounded ((hF i).mul hg) 1)

theorem action (data : SquareData Y w) {f : Field n} (hf : ContDiff ℝ 2 f)
    (a b : ℝ)
    (H : ∀ g : Field n, ContDiff ℝ 1 g → ∀ (i j : Idx n) (k : Fin 3),
      (∫ x, w i j x * along (Y i j k) (along (Y i j k) f) x * g x ∂πN n) =
      -(∫ x, w i j x * along (Y i j k) f x * along (Y i j k) g x ∂πN n)) :
    weakSquare Y w a b f (squareOperator Y w a b f) := by
  let D : Idx n → Idx n → Fin 3 → Field n :=
    fun i j k x => w i j x * along (Y i j k) (along (Y i j k) f) x
  have hc (i j : Idx n) (k : Fin 3) : Continuous (D i j k) := by
    exact (data.weight i j).1.continuous.mul
      (continuous_twice_along (data.smooth i j k) hf)
  have hk (i j : Idx n) : Continuous (fun x => ∑ k, D i j k x) := by
    apply continuous_finsetSum
    intro k _
    exact hc i j k
  have hj (i : Idx n) : Continuous (fun x => ∑ j, ∑ k, D i j k x) := by
    apply continuous_finsetSum
    intro j _
    exact hk i j
  have hi : Continuous (fun x => ∑ i, ∑ j, ∑ k, D i j k x) := by
    apply continuous_finsetSum
    intro i _
    exact hj i
  have hop : squareOperator Y w a b f =
      fun x => (a*b) * ∑ i, ∑ j, ∑ k, D i j k x := by
    funext x
    simp only [squareOperator, D, Finset.mul_sum]
  rw [hop]
  constructor
  · exact continuous_const.mul hi
  · intro g hg
    have ik (i j : Idx n) :=
      integral_test_sum (D i j) (hc i j) hg.continuous
    have ij (i : Idx n) :=
      integral_test_sum (fun j x => ∑ k, D i j k x) (hk i) hg.continuous
    have ii :=
      integral_test_sum (fun i x => ∑ j, ∑ k, D i j k x) hj hg.continuous
    change (∫ x, ((a*b) * ∑ i, ∑ j, ∑ k, D i j k x) * g x ∂πN n) = _
    simp only [mul_assoc (a*b)]
    rw [integral_const_mul, ii]
    simp only [ij, ik]
    simp only [D, H g hg, Finset.sum_neg_distrib, mul_neg, neg_mul]

end EnergyProof

end Landau
