-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_normalization (n : ℕ) :
    ENNReal.ofReal (2 / (Count n * (Count n - 1))) *
      (((n + 2 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)) = 2 := by
  have heq : Count n - 1 = ((n + 1 : ℕ) : ℝ) := by
    unfold Count
    push_cast
    ring
  have hpos : 0 < Count n * (Count n - 1) := by
    rw [heq]
    unfold Count
    positivity
  have hcast : ENNReal.ofReal (Count n * (Count n - 1)) =
      ((n + 2 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [heq, ENNReal.ofReal_mul (by unfold Count; positivity)]
    simp only [Count, ENNReal.ofReal_natCast]
  rw [← hcast, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ hpos.ne']
  norm_num

theorem flux_sum {n : ℕ} {A : Idx n → Idx n → Gas n → ℝ≥0∞} {d : ℝ≥0∞}
    (hm : ∀ i j, Measurable (A i j)) (h0 : ∀ i x, A i i x = 0)
    (hpair : ∀ i j, i ≠ j → (∫⁻ x, A i j x ∂flatVol n) = d) :
    (∫⁻ x, ENNReal.ofReal (2/(Count n*(Count n-1))) * ∑ i, ∑ j, A i j x ∂flatVol n) =
      2*d := by
  have hrow (i : Idx n) :
      (∫⁻ x, ∑ j, A i j x ∂flatVol n) = ((n + 1 : ℕ) : ℝ≥0∞) * d := by
    have hdiag : (∫⁻ x, A i i x ∂flatVol n) = 0 := by
      simp [h0]
    rw [lintegral_finsetSum _ (fun j _ => hm i j)]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag, add_zero]
    calc
      _ = ∑ _j ∈ (Finset.univ : Finset (Idx n)).erase i, d := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact hpair i j (Finset.mem_erase.mp hj).1.symm
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show n + 2 - 1 = n + 1 by omega]
  have hmrow (i : Idx n) : Measurable (fun x => ∑ j, A i j x) := by
    exact Finset.measurable_sum _ (fun j _ => hm i j)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun i _ => hmrow i)]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Idx,
    Fintype.card_fin, nsmul_eq_mul]
  simpa only [mul_assoc] using
    congrArg (fun c : ℝ≥0∞ => c * d) (flux_normalization n)

end Landau
