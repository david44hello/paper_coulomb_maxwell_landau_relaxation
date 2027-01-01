-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

theorem mean_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : V → E}
    (hm : ∀ i, Measurable (X i)) (hl : ∀ i, HasLaw (X i) (lawV f) P)
    (hind : iIndepFun X P) (hgm : Measurable g) (hi : Integrable g (lawV f)) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => mean g (batch X n w)) atTop (𝓝 (∫ v, g v ∂lawV f)) := by
  let Y : ℕ → Ω → E := fun i => g ∘ X i
  have hmap (i : ℕ) : P.map (X i) = lawV f := (hl i).map_eq
  have hi0 : Integrable (Y 0) P := by
    change Integrable (g ∘ X 0) P
    apply (integrable_map_measure hgm.aestronglyMeasurable (hm 0).aemeasurable).mp
    rw [hmap 0]
    exact hi
  have heq : (∫ v, g v ∂lawV f) = ∫ w, Y 0 w ∂P := by
    rw [← hmap 0]
    exact integral_map (hm 0).aemeasurable hgm.aestronglyMeasurable
  have hYind : iIndepFun Y P :=
    hind.comp (fun _ => g) (fun _ => hgm)
  have hYid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := by
    have hXid : IdentDistrib (X i) (X 0) P P :=
      ⟨(hm i).aemeasurable, (hm 0).aemeasurable,
        (hmap i).trans (hmap 0).symm⟩
    exact hXid.comp hgm
  have hlln : ∀ᵐ w ∂P, Tendsto
      (fun k : ℕ => (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Y i w)
      atTop (𝓝 (∫ w, Y 0 w ∂P)) := by
    apply ProbabilityTheory.strong_law_ae Y hi0
    · intro i j hij
      exact hYind.indepFun hij
    · exact hYid
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (Nat.le_add_right n 2)
  have hmean (w : Ω) (n : ℕ) :
      mean g (batch X n w) =
        ((↑(n + 2) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 2), Y i w) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [heq]
  filter_upwards [hlln] with w hw
  simp only [hmean]
  exact hw.comp hshift

end Sample

end Landau
