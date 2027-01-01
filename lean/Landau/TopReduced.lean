-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma principal_parseval {n : ℕ} {x : Gas n} (A : Principal x) (z : V) :
    ‖z‖ ^ 2 = inner ℝ (A.e 0) z ^ 2 + inner ℝ (A.e 1) z ^ 2 +
      inner ℝ (A.e 2) z ^ 2 := by
  let S : Spectrum :=
    { e := A.e
      ortho := A.ortho
      first := 3 / 2
      second := 1
      third := 1 / 2
      ordered := by norm_num
      full := by norm_num
      trace := by norm_num }
  exact orthogonal_energy S z

private lemma top_reduced_scalar {m u L B C : ℝ}
    (hm : 0 < m) (hL : L = 3*m*(1-u))
    (hB : B ≤ 3*m*u) (hC : C ≤ 3*m*u) (a b c : ℝ) :
    3*u*a^2 + 3*(1-u)*(b^2+c^2) ≤
      3*(a^2+b^2+c^2) - (L*a^2+B*b^2+C*c^2)/m := by
  rw [le_sub_comm, div_le_iff₀ hm, hL]
  calc
    3*m*(1-u)*a^2 + B*b^2 + C*c^2
        ≤ 3*m*(1-u)*a^2 + (3*m*u)*b^2 + (3*m*u)*c^2 := by
          exact add_le_add
            (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hB (sq_nonneg b)))
            (mul_le_mul_of_nonneg_right hC (sq_nonneg c))
    _ = (3*(a^2+b^2+c^2) - (3*u*a^2 + 3*(1-u)*(b^2+c^2)))*m := by
          ring

theorem top_reduced {n : ℕ} {x : Gas n} (A : Principal x)
    {u : ℝ} (hu : A.L = 3*Count n*(1-u)) (hx : x ∈ shell n) (w : Gas n) :
    3*u*component (A.e 0) w + 3*(1-u)*(component (A.e 1) w + component (A.e 2) w) ≤
      reducedAt x w := by
  have htrace : A.L + A.B + A.C = 3 * Count n := A.trace.trans hx.1
  rw [hu, mul_sub, mul_one] at htrace
  have hB : A.B ≤ 3 * Count n * u := by
    linarith only [htrace, A.sorted.1]
  have hC : A.C ≤ 3 * Count n * u := A.sorted.2.1.trans hB
  unfold component reducedAt
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [A.diag (w j), principal_parseval A (w j)]
  exact top_reduced_scalar (count_pos n) hu hB hC
    (inner ℝ (A.e 0) (w j)) (inner ℝ (A.e 1) (w j)) (inner ℝ (A.e 2) (w j))

end Landau
