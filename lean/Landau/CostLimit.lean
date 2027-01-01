-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Weights
public import Landau.WeightLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma cost_sum_iSup {ι : Type} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hf : ∀ i, Monotone (f i)) :
    (∑ i ∈ s, ⨆ k : ℕ, f i k) = ⨆ k : ℕ, ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih]
    have hs : Monotone (fun k : ℕ => ∑ i ∈ s, f i k) := by
      intro k l hkl
      exact Finset.sum_le_sum fun i _ => hf i hkl
    have ht : Monotone (fun k : ℕ => f a k + ∑ i ∈ s, f i k) := by
      intro k l hkl
      exact add_le_add (hf a hkl) (hs hkl)
    exact tendsto_nhds_unique
      ((tendsto_atTop_iSup (hf a)).add (tendsto_atTop_iSup hs))
      (tendsto_atTop_iSup ht)

theorem cost_limit {n : ℕ} {γ : ℝ} (hγ : γ ≤ 0) {g : Flux n}
    (hg : ∀ i j, MemLp (g i j) 2 (πN n)) :
    cost γ g = ⨆ k : ℕ, regularCost γ ((k:ℝ)+1)⁻¹ g := by
  let F : Idx n → Idx n → ℕ → ℝ≥0∞ := fun i j k =>
    ∫⁻ x, (ENNReal.ofReal (‖x i - x j‖^2 + ((k:ℝ)+1)⁻¹))^(γ/2) *
      ENNReal.ofReal (‖g i j x‖^2) ∂πN n
  have hF : ∀ i j, Monotone (F i j) := by
    intro i j k l hkl
    have he : ((l:ℝ)+1)⁻¹ ≤ ((k:ℝ)+1)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact add_le_add (Nat.cast_le.mpr hkl) le_rfl
    dsimp only [F]
    apply lintegral_mono
    intro x
    exact mul_le_mul_of_nonneg_right
      (weight_antitone hγ he (x i - x j)) (by exact bot_le)
  have hlim (i j : Idx n) :
      (∫⁻ x, pairWeight γ (x i - x j) *
        ENNReal.ofReal (‖g i j x‖^2) ∂πN n) = ⨆ k : ℕ, F i j k := by
    exact (regular_integral_limit (fun x : Gas n => x i - x j) (g i j)
      (by fun_prop) (hg i j).aestronglyMeasurable hγ).symm
  unfold cost regularCost
  rw [← ENNReal.mul_iSup]
  congr 1
  calc
    _ = ∑ i, ⨆ k : ℕ, ∑ j, F i j k := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← cost_sum_iSup Finset.univ (F i) (hF i)]
      exact Finset.sum_congr rfl fun j _ => hlim i j
    _ = ⨆ k : ℕ, ∑ i, ∑ j, F i j k := by
      apply cost_sum_iSup Finset.univ (fun i k => ∑ j, F i j k)
      intro i k l hkl
      exact Finset.sum_le_sum fun j _ => hF i j hkl

end Landau
