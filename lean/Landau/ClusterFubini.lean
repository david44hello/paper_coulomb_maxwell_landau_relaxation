-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private theorem replace_coordinate_of_split {I : Type} [Fintype I] [DecidableEq I]
    (i : I) {f g : (I → V) → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (h : ∀ x, (∫ v : V, f (Function.update x i v)) ≤
               ∫ v : V, g (Function.update x i v))
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    {e : (I → V) ≃ᵐ V × Y}
    (he : MeasurePreserving e volume ((volume : Measure V).prod ν))
    (hs : ∀ (x : I → V) (v : V), e (Function.update x i v) = (v, (e x).2)) :
    (∫ x, f x) ≤ ∫ x, g x := by
  have hreduce (F : (I → V) → ℝ) (hF : Integrable F volume) :
      Integrable (fun y : Y => ∫ v : V, F (e.symm (v, y))) ν ∧
      (∫ x, F x) = ∫ y, (∫ v : V, F (e.symm (v, y))) ∂ν := by
    have hFm : Integrable F (Measure.map e.symm ((volume : Measure V).prod ν)) := by
      rw [he.symm.map_eq]
      exact hF
    have hF' : Integrable (fun p : V × Y => F (e.symm p))
        ((volume : Measure V).prod ν) :=
      (integrable_map_measure hFm.aestronglyMeasurable
        he.symm.measurable.aemeasurable).mp hFm
    constructor
    · first
      | exact hF'.integral_prod_left
      | exact hF'.integral_prod_right
    · calc
        (∫ x, F x) =
            ∫ x, F x ∂Measure.map e.symm ((volume : Measure V).prod ν) := by
              rw [he.symm.map_eq]
        _ = ∫ p, F (e.symm p) ∂(volume : Measure V).prod ν := by
              exact integral_map he.symm.measurable.aemeasurable
                hFm.aestronglyMeasurable
        _ = _ := integral_prod_symm _ hF'
  obtain ⟨hf', ef⟩ := hreduce f hf
  obtain ⟨hg', eg⟩ := hreduce g hg
  rw [ef, eg]
  refine integral_mono hf' hg' ?_
  intro y
  have hu (v : V) :
      Function.update (e.symm (0, y)) i v = e.symm (v, y) := by
    apply e.injective
    simp only [hs, e.apply_symm_apply]
  simpa only [hu] using h (e.symm (0, y))

private theorem coordinate_prod {I : Type} [Fintype I] [DecidableEq I]
    (i : I) (b : I → ℝ≥0∞) :
    b i * (∏ j : {j : I // j ≠ i}, b j.val) = ∏ j, b j := by
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
  apply congrArg (fun t : ℝ≥0∞ => b i * t)
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ hj
    exact Subtype.ext hj
  · intro j hj
    exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rfl

private theorem coordinate_pi_unique {I : Type} [Fintype I]
    {μ : Measure (I → V)}
    (hμ : ∀ s : I → Set V, (∀ j, MeasurableSet (s j)) →
      μ (Set.pi Set.univ s) = ∏ j, volume (s j)) :
    μ = Measure.pi (fun _ : I => (volume : Measure V)) := by
  first
  | apply Measure.pi_eq
    exact hμ
  | symm
    apply Measure.pi_eq
    exact hμ

private theorem coordinate_split {I : Type} [Fintype I] [DecidableEq I]
    (i : I) :
    ∃ e : (I → V) ≃ᵐ V × ({j : I // j ≠ i} → V),
      MeasurePreserving e volume
        ((volume : Measure V).prod
          (Measure.pi (fun _ : {j : I // j ≠ i} => (volume : Measure V)))) ∧
      ∀ (x : I → V) (v : V), e (Function.update x i v) = (v, (e x).2) := by
  let J := {j : I // j ≠ i}
  let join : V × (J → V) → I → V := fun p j =>
    if hj : j = i then p.1 else p.2 ⟨j, hj⟩
  have hjoin_meas : Measurable join := by
    apply measurable_pi_lambda
    intro j
    change Measurable (fun p : V × (J → V) => join p j)
    by_cases hj : j = i
    · simp only [join, dif_pos hj]
      exact measurable_fst
    · simp only [join, dif_neg hj]
      exact (measurable_pi_apply (⟨j, hj⟩ : J)).comp measurable_snd
  let e : (I → V) ≃ᵐ V × (J → V) :=
    { toFun := fun x => (x i, fun j => x j.val)
      invFun := join
      left_inv := by
        intro x
        funext j
        by_cases hj : j = i <;> simp [join, hj]
      right_inv := by
        intro p
        apply Prod.ext
        · simp [join]
        · funext j
          simp [join, j.property]
      measurable_toFun := by
        apply Measurable.prodMk
        · exact measurable_pi_apply i
        · apply measurable_pi_lambda
          intro j
          exact measurable_pi_apply j.val
      measurable_invFun := hjoin_meas }
  have hjoin : MeasurePreserving e.symm
      ((volume : Measure V).prod
        (Measure.pi (fun _ : J => (volume : Measure V))))
      (Measure.pi (fun _ : I => (volume : Measure V))) := by
    refine ⟨e.symm.measurable, ?_⟩
    apply coordinate_pi_unique
    intro s hs
    have hsm : MeasurableSet (Set.pi Set.univ s) := by
      have heq : Set.pi Set.univ s =
          ⋂ j : I, (fun x : I → V => x j) ⁻¹' s j := by
        ext x
        simp [Set.mem_pi]
      rw [heq]
      exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (hs j)
    have hpre : e.symm ⁻¹' (Set.pi Set.univ s) =
        s i ×ˢ (Set.pi Set.univ (fun j : J => s j.val)) := by
      apply Set.ext
      intro p
      change join p ∈ Set.pi Set.univ s ↔
        p.1 ∈ s i ∧ p.2 ∈ Set.pi Set.univ (fun j : J => s j.val)
      constructor
      · intro hp
        constructor
        · simpa [join] using hp i (Set.mem_univ i)
        · intro j _
          simpa [join, j.property] using hp j.val (Set.mem_univ j.val)
      · rintro ⟨hp, hq⟩ j _
        by_cases hj : j = i
        · subst j
          simpa [join] using hp
        · simpa [join, hj] using hq ⟨j, hj⟩ (Set.mem_univ _)
    rw [Measure.map_apply e.symm.measurable hsm, hpre,
      Measure.prod_prod, Measure.pi_pi]
    exact coordinate_prod i (fun j => volume (s j))
  refine ⟨e, hjoin.symm, ?_⟩
  intro x v
  apply Prod.ext
  · change Function.update x i v i = v
    simp
  · funext j
    change Function.update x i v j.val = x j.val
    exact Function.update_of_ne j.property v x

open MeasureTheory.Measure in
theorem replace_coordinate {I : Type} [Fintype I] [DecidableEq I]
    (i : I) {f g : (I → V) → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (h : ∀ x, (∫ v : V, f (Function.update x i v)) ≤
               ∫ v : V, g (Function.update x i v)) :
    (∫ x, f x) ≤ ∫ x, g x := by
  obtain ⟨e, he, hs⟩ := coordinate_split i
  exact replace_coordinate_of_split i hf hg h he hs

end Cluster

end Landau
