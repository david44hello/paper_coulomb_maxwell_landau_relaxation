-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction
public import Landau.TangentDual

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- A common shift and a radial correction are invisible to a tangent family. -/
private lemma axis_remove {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (x z : ι → E) (b : ι → ℝ) (e m : E) (t : ℝ)
    (hz : ∑ i, z i = 0) (hx : ∑ i, inner ℝ (x i) (z i) = 0) :
    ∑ i, inner ℝ (z i) (b i • e - m - t • x i) = ∑ i, b i * inner ℝ e (z i) := by
  have hc : ∑ i, inner ℝ (z i) m = 0 := by
    rw [← sum_inner, hz, inner_zero_left]
  have hr : ∑ i, t * inner ℝ (x i) (z i) = 0 := by
    rw [← Finset.mul_sum, hx, mul_zero]
  have hi : ∀ i, inner ℝ (z i) (b i • e - m - t • x i) =
      b i * inner ℝ e (z i) - inner ℝ (z i) m - t * inner ℝ (x i) (z i) := by
    intro i
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm e (z i), real_inner_comm (x i) (z i)]
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hc, hr, sub_zero, sub_zero]

/-- The row pairing in coordinates. -/
private lemma axis_row {n : ℕ} (z : Gas n) (e : V) (b : Row n) :
    inner ℝ b (spatialRow z e) = ∑ i, b i * inner ℝ e (z i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change inner ℝ (b i) (inner ℝ e (z i) : ℝ) = b i * inner ℝ e (z i)
  rw [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

theorem axis_pair {n : ℕ} {x z : Gas n} (h : Tangent x z) (e : V) (b : Row n) :
    (∑ i, inner ℝ (z i) (tangentPart x (fun j => b j • e) i)) =
      inner ℝ b (spatialRow z e) := by
  rw [axis_row]
  exact axis_remove x z (fun i => b i) e ((Count n)⁻¹ • ∑ j, b j • e)
    ((∑ r, inner ℝ (x r) (b r • e)) / (3 * Count n)) h.1 h.2

end Landau
