-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.BallDiameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma seven_affine_energy (w : V) {T : ℝ} (hT : 0 < T)
    {y : Gas 5} (hy : y ∈ shell 5) :
    (∑ i, ‖w + √T • y i‖ ^ 2) = 7 * ‖w‖ ^ 2 + 21 * T := by
  have hcard : Fintype.card (Idx 5) = 7 := by
    norm_num [Idx]
  have he : (∑ i, ‖y i‖ ^ 2) = 21 := by
    calc
      _ = 3 * Count 5 := hy.1
      _ = 21 := by norm_num [Count]
  have hz : (∑ i, y i) = 0 := hy.2
  have hcross : (∑ i, inner ℝ w (√T • y i)) = 0 := by
    rw [← inner_sum, ← Finset.smul_sum, hz, smul_zero, inner_zero_right]
  have hscale (i : Idx 5) : ‖√T • y i‖ ^ 2 = T * ‖y i‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hT.le]
  simp only [norm_add_sq_real, hscale, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    ← Finset.mul_sum, hcross, he]
  norm_num <;> ring

private lemma seven_offset_energy (a : Data A) :
    7 * ‖offset 5 a‖ ^ 2 + 21 * variance 5 a =
      3 * Count n - observed a := by
  have hc : Count 5 = 7 := by norm_num [Count]
  unfold offset variance used
  rw [hc, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < (7 : ℝ)⁻¹)]
  ring

theorem hot_tail (r : Frame A 5) (a : Data A) {y : Gas 5} (hy : y ∈ shell 5)
    (hv : 0 < variance 5 a) (hl : L < 3 * Count n - observed a) :
    3 * Count n - observed a ≤ 7 * hotTail L Aᶜ (fill r a y) := by
  let E : Idx 5 → ℝ := fun i => ‖fill r a y (r.inc i)‖ ^ 2
  have hE : (∑ i, E i) = 3 * Count n - observed a := by
    simp only [E, r.fill_at]
    rw [seven_affine_energy (offset 5 a) hv hy, seven_offset_energy a]
  have htail :
      (∑ i, if L/7 < E i then E i else 0) =
        hotTail L Aᶜ (fill r a y) := by
    unfold hotTail
    refine Finset.sum_bij (fun i _ => r.inc i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_compl.mpr (r.outside i)
    · intro i _ j _ hij
      exact r.inc.injective hij
    · intro j hj
      exact ⟨r.back j, Finset.mem_univ _, r.right j (Finset.mem_compl.mp hj)⟩
    · intro i _
      rfl
  have hcard : Fintype.card (Idx 5) = 7 := by
    norm_num [Idx]
  have hnonneg (i : Idx 5) : 0 ≤ E i := by
    exact sq_nonneg ‖fill r a y (r.inc i)‖
  have hlarge : L < ∑ i, E i := by
    rw [hE]
    exact hl
  have ht := tuple_energy_tail E hcard hnonneg hlarge
  rw [hE, htail] at ht
  exact ht

end Peel

end Landau
