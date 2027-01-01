-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathBasic
public import Landau.BathFirst
public import Landau.BathFiniteEntropy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma mix_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u w g : V → E}
    (hu : Integrable u volume) (hw : Integrable w volume)
    (a b : ℝ) (hg : ∀ v, g v = a • u v + b • w v) :
    Integrable g volume ∧
      (∫ v, g v) = a • (∫ v, u v) + b • (∫ v, w v) := by
  have hscale (c : ℝ) {q : V → E} (hq : Integrable q volume) :
      Integrable (fun v => c • q v) volume := by
    first
    | exact hq.smul c
    | exact hq.const_smul c
    | exact (c • ContinuousLinearMap.id ℝ E).integrable_comp hq
  have ha := hscale a hu
  have hb := hscale b hw
  rw [funext hg]
  refine ⟨ha.add hb, ?_⟩
  rw [integral_add ha hb, integral_smul, integral_smul]

theorem sample_normalized (hr : 2 ≤ R) : Normalized (sample R) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hrpos : 0 < R := by linarith
  obtain ⟨hs, _, _, hp, C, hC, hb⟩ := sample_bounds hr
  have hmeas : Measurable (sample R) := hs.continuous.measurable
  obtain ⟨_, _, hi₁, hm₁, hei₁, he₁⟩ := gas_data hhalf
  obtain ⟨_, _, hi₂, hm₂, hei₂, he₂⟩ := gas_data hrpos
  obtain ⟨hfi₁, hf₁⟩ := gas_first hhalf
  obtain ⟨hfi₂, hf₂⟩ := gas_first hrpos
  have ht := (fraction_bounds hr).2.2.2
  obtain ⟨hi, hm⟩ := mix_integral (g := sample R)
    hi₁ hi₂ (1 - fraction R) (fraction R) (by
      intro v
      simp only [sample, cool, warm, smul_eq_mul])
  obtain ⟨hfi, hf⟩ := mix_integral
    (g := fun v => sample R v • v)
    hfi₁ hfi₂ (1 - fraction R) (fraction R) (by
      intro v
      simp only [sample, cool, warm, add_smul, smul_smul])
  obtain ⟨hei, he⟩ := mix_integral
    (g := fun v => ‖v‖^2 * sample R v)
    hei₁ hei₂ (1 - fraction R) (fraction R) (by
      intro v
      simp only [sample, cool, warm, smul_eq_mul]
      ring)
  refine ⟨⟨hmeas, Filter.Eventually.of_forall (fun v => (hp v).le), ?_⟩,
    hfi, ?_, ?_, bounded_relative hp hmeas hi hei hC hb⟩
  · simpa only [hm₁, hm₂, smul_eq_mul, mul_one, sub_add_cancel] using hm
  · simpa only [hf₁, hf₂, smul_zero, add_zero] using hf
  · rw [he, he₁, he₂]
    simp only [smul_eq_mul]
    linear_combination 3 * ht

end Bath

end Landau
