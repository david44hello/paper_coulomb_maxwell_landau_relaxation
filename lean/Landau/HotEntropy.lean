-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Translated

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem entropy_pull {n : ℕ} {μ ν : Measure (Gas n)} {A : Gas n → Gas n}
    (hp : MeasurePreserving A μ ν) {F : Field n} (hd : Density ν F) :
    Density μ (F ∘ A) ∧ hotEntropy ν F = hotEntropy μ (F ∘ A) := by
  rw [← hp.map_eq] at hd ⊢
  have hA : AEMeasurable A μ := hp.measurable.aemeasurable
  constructor
  · refine ⟨hd.meas.comp hp.measurable, ?_, ?_⟩
    · exact ae_of_ae_map hA hd.nonneg
    · exact (integral_map hA hd.meas.aestronglyMeasurable).symm.trans hd.mass
  · have hG : AEStronglyMeasurable (fun x => F x * log (F x)) (μ.map A) :=
      (hd.meas.mul hd.meas.log).aestronglyMeasurable
    have hfin : FiniteH (μ.map A) F ↔ FiniteH μ (F ∘ A) :=
      integrable_map_measure hG hA
    have heq : H (μ.map A) F = H μ (F ∘ A) :=
      integral_map hA hG
    unfold hotEntropy
    by_cases hf : FiniteH (μ.map A) F
    · rw [if_pos hf, if_pos (hfin.mp hf)]
      unfold h
      rw [heq]
    · rw [if_neg hf, if_neg (mt hfin.mpr hf)]

end Landau
