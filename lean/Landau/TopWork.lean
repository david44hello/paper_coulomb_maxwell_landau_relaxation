-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem top_work {n : ℕ} {x : Gas n} (A : Principal x) (w : Gas n) (u : ℝ) :
    let p := ∑ i, inner ℝ (A.e 0) (x i) * inner ℝ (A.e 0) (w i)
    let r := ∑ i, inner ℝ (A.e 1) (x i) * inner ℝ (A.e 1) (w i)
    let t := ∑ i, inner ℝ (A.e 2) (x i) * inner ℝ (A.e 2) (w i)
    (∑ i, inner ℝ (axproj (A.e 0) x i - (1-u) • x i) (w i)) = u*p - (1-u)*(r+t) := by
  have hspan : Submodule.span ℝ (Set.range A.e) = ⊤ :=
    A.ortho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [V])
  let b : OrthonormalBasis (Fin 3) ℝ V :=
    OrthonormalBasis.mk A.ortho (by simp [hspan])
  have hexp (v : V) :
      inner ℝ (A.e 0) v • A.e 0 + inner ℝ (A.e 1) v • A.e 1 +
        inner ℝ (A.e 2) v • A.e 2 = v := by
    simpa [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, b] using
      b.sum_repr v
  have hinner (v z : V) :
      inner ℝ v z =
        inner ℝ (A.e 0) v * inner ℝ (A.e 0) z +
        inner ℝ (A.e 1) v * inner ℝ (A.e 1) z +
        inner ℝ (A.e 2) v * inner ℝ (A.e 2) z := by
    simpa only [inner_add_left, real_inner_smul_left] using
      congrArg (fun y : V => inner ℝ y z) (hexp v).symm
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [axproj, inner_sub_left, real_inner_smul_left]
  rw [hinner (x i) (w i)]
  ring

end Landau
