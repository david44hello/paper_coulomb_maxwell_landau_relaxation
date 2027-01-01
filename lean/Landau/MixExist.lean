-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Mixing
public import Landau.PairBorel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private abbrev MixLabel (n : ℕ) :=
  {U : ParticleOp n // labelOrthogonal U}

private def mixOne (n : ℕ) : MixLabel n :=
  ⟨ContinuousLinearMap.id ℝ (Row n), ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Reversed composition makes left translation act by right composition. -/
private def mixMul {n : ℕ} (a b : MixLabel n) : MixLabel n :=
  ⟨b.val.comp a.val,
    ⟨fun z => (b.property.1 (a.val z)).trans (a.property.1 z),
     fun z => (b.property.2 (a.val z)).trans (a.property.2 z)⟩⟩

private lemma mixInverse {n : ℕ} (a : MixLabel n) :
    ∃ b : MixLabel n, mixMul b a = mixOne n := by
  let f : Row n →ₗᵢ[ℝ] Row n :=
    { toLinearMap := a.val.toLinearMap
      norm_map' := a.property.1 }
  have hs : Function.Surjective a.val.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective]
    exact f.injective
  let e : Row n ≃ₗ[ℝ] Row n :=
    LinearEquiv.ofBijective a.val.toLinearMap ⟨f.injective, hs⟩
  let b : ParticleOp n := e.symm.toLinearMap.toContinuousLinearMap
  have hb (z : Row n) : a.val (b z) = z :=
    e.apply_symm_apply z
  have hbo : labelOrthogonal b := by
    constructor
    · intro z
      rw [← a.property.1 (b z), hb z]
    · intro z
      rw [← a.property.2 (b z), hb z]
  refine ⟨⟨b, hbo⟩, ?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  exact hb z

private def mixGroup (n : ℕ) : Group (MixLabel n) where
  mul := mixMul
  one := mixOne n
  inv a := Classical.choose (mixInverse a)
  mul_assoc a b c := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    rfl
  one_mul a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    rfl
  mul_one a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    rfl
  inv_mul_cancel a := Classical.choose_spec (mixInverse a)

private lemma mixMul_continuous (n : ℕ) :
    Continuous (fun p : MixLabel n × MixLabel n => mixMul p.1 p.2) := by
  have h₁ : Continuous (fun p : MixLabel n × MixLabel n => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun p : MixLabel n × MixLabel n => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (h₂.mul h₁).subtype_mk (fun p => (mixMul p.1 p.2).property)

private lemma mixTopologicalGroup (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [ContinuousMul G] :
    IsTopologicalGroup G where
  continuous_mul := continuous_mul
  continuous_inv := by
    rw [continuous_iff_isClosed]
    intro s hs
    let t : Set (G × G) := {p | p.1 * p.2 = 1 ∧ p.2 ∈ s}
    have hp : IsClosed {p : G × G | p.1 * p.2 = (1 : G)} :=
      isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
    have ht : IsClosed t := hp.inter (hs.preimage continuous_snd)
    have he : (fun x : G => x⁻¹) ⁻¹' s = Prod.fst '' t := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        exact ⟨(x, x⁻¹), ⟨mul_inv_cancel x, hx⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, hab, hax⟩
        change a = x at hax
        subst x
        change a * b = 1 ∧ b ∈ s at hab
        have hi : a⁻¹ = b := by
          simpa only [mul_one, inv_mul_cancel_left] using
            congrArg (fun y : G => a⁻¹ * y) hab.1.symm
        change a⁻¹ ∈ s
        rw [hi]
        exact hab.2
    change IsClosed ((fun x : G => x⁻¹) ⁻¹' s)
    rw [he]
    exact (ht.isCompact.image continuous_fst).isClosed

open MeasureTheory.Measure in
private lemma mixHaar (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧
      ∀ a : G, MeasurePreserving (fun b : G => a * b) μ μ := by
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by
      change (interior (Set.univ : Set G)).Nonempty
      rw [interior_univ]
      exact Set.univ_nonempty⟩
  refine ⟨Measure.haarMeasure K, ⟨?_⟩, ?_⟩
  · change Measure.haarMeasure K (K : Set G) = 1
    apply Measure.haarMeasure_self
  · intro a
    apply measurePreserving_mul_left

private lemma mixSupport {n : ℕ} [MeasurableSpace (MixLabel n)]
    (ν : Measure (MixLabel n))
    (hm : Measurable (fun a : MixLabel n => a.val)) :
    ∀ᵐ U ∂ν.map (fun a : MixLabel n => a.val), labelOrthogonal U := by
  have hs : MeasurableSet {U : ParticleOp n | labelOrthogonal U} :=
    (isClosed_label n).isClosed.measurableSet
  exact (ae_map_iff hm.aemeasurable hs).2
    (Filter.Eventually.of_forall fun a => a.property)

private lemma mixRight {n : ℕ} [MeasurableSpace (MixLabel n)]
    (ν : Measure (MixLabel n))
    (hm : Measurable (fun a : MixLabel n => a.val))
    (ht : ∀ a : MixLabel n, MeasurePreserving (fun b => mixMul a b) ν ν)
    (A : ParticleOp n) (hA : labelOrthogonal A) :
    MeasurePreserving (fun U => U.comp A)
      (ν.map (fun a : MixLabel n => a.val))
      (ν.map (fun a : MixLabel n => a.val)) := by
  let a : MixLabel n := ⟨A, hA⟩
  have hc : Continuous (fun U : ParticleOp n => U * A) :=
    continuous_id.mul continuous_const
  have hr : Measurable (fun U : ParticleOp n => U.comp A) :=
    hc.measurable
  refine ⟨hr, ?_⟩
  rw [Measure.map_map hr hm]
  change ν.map ((fun b : MixLabel n => b.val) ∘
    (fun b : MixLabel n => mixMul a b)) =
      ν.map (fun b : MixLabel n => b.val)
  rw [← Measure.map_map hm (ht a).measurable, (ht a).map_eq]

theorem mixing_exists (n : ℕ) : Nonempty (Mixing n) := by
  letI : Group (MixLabel n) := mixGroup n
  letI : CompactSpace (MixLabel n) :=
    isCompact_iff_compactSpace.mp (isClosed_label n)
  letI : ContinuousMul (MixLabel n) := ⟨mixMul_continuous n⟩
  letI : IsTopologicalGroup (MixLabel n) :=
    mixTopologicalGroup (MixLabel n)
  letI : MeasurableSpace (MixLabel n) := borel (MixLabel n)
  letI : BorelSpace (MixLabel n) := ⟨rfl⟩
  obtain ⟨ν, hν, ht⟩ := mixHaar (MixLabel n)
  letI : IsProbabilityMeasure ν := hν
  have hm : Measurable (fun a : MixLabel n => a.val) :=
    (show Continuous (fun a : MixLabel n => a.val) from
      continuous_subtype_val).measurable
  refine ⟨{
    μ := ν.map (fun a : MixLabel n => a.val)
    prob := ?_
    support := mixSupport ν hm
    right := mixRight ν hm ht
  }⟩
  constructor
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

end Landau
