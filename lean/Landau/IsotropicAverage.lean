-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def preserves (m : C(E,V)) (U : E →L[ℝ] E) : Prop :=
  (∀ z, ‖U z‖ = ‖z‖) ∧ ∀ z, m (U z) = m z

private structure InvariantAverage (m : C(E,V)) where
  μ : Measure (E →L[ℝ] E)
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ U ∂μ, preserves m U
  right : ∀ A : E →L[ℝ] E, preserves m A → MeasurePreserving (fun U => U.comp A) μ μ

private lemma isClosed_label (m : C(E,V)) :
    IsCompact {U : E →L[ℝ] E | preserves m U} := by
  letI : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have he : {U : E →L[ℝ] E | preserves m U} =
      (⋂ z : E, {U : E →L[ℝ] E | ‖U z‖ = ‖z‖}) ∩
        ⋂ z : E, {U : E →L[ℝ] E | m (U z) = m z} := by
    ext U
    simp only [preserves, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  have closed : IsClosed {U : E →L[ℝ] E | preserves m U} := by
    rw [he]
    refine IsClosed.inter (isClosed_iInter fun z => ?_) (isClosed_iInter fun z => ?_)
    · exact isClosed_eq (show Continuous (fun U : E →L[ℝ] E => ‖U z‖) by fun_prop) continuous_const
    · exact isClosed_eq (show Continuous (fun U : E →L[ℝ] E => m (U z)) by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset closed ?_
  intro U hU
  refine mem_closedBall_zero_iff.2 (U.opNorm_le_bound zero_le_one fun z => ?_)
  rw [one_mul]
  exact (hU.1 z).le

private abbrev MixLabel (m : C(E,V)) :=
  {U : (E →L[ℝ] E) // preserves m U}

private def mixOne (m : C(E,V)) : MixLabel m :=
  ⟨ContinuousLinearMap.id ℝ (E), ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Reversed composition makes left translation act by right composition. -/
private def mixMul {m : C(E,V)} (a b : MixLabel m) : MixLabel m :=
  ⟨b.val.comp a.val,
    ⟨fun z => (b.property.1 (a.val z)).trans (a.property.1 z),
     fun z => (b.property.2 (a.val z)).trans (a.property.2 z)⟩⟩

private lemma mixInverse {m : C(E,V)} (a : MixLabel m) :
    ∃ b : MixLabel m, mixMul b a = mixOne m := by
  let f : E →ₗᵢ[ℝ] E :=
    { toLinearMap := a.val.toLinearMap
      norm_map' := a.property.1 }
  have hs : Function.Surjective a.val.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective]
    exact f.injective
  let e : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective a.val.toLinearMap ⟨f.injective, hs⟩
  let b : (E →L[ℝ] E) := e.symm.toLinearMap.toContinuousLinearMap
  have hb (z : E) : a.val (b z) = z :=
    e.apply_symm_apply z
  have hbo : preserves m b := by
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

private def mixGroup (m : C(E,V)) : Group (MixLabel m) where
  mul := mixMul
  one := mixOne m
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

private lemma mixMul_continuous (m : C(E,V)) :
    Continuous (fun p : MixLabel m × MixLabel m => mixMul p.1 p.2) := by
  have h₁ : Continuous (fun p : MixLabel m × MixLabel m => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous (fun p : MixLabel m × MixLabel m => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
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

private lemma mixSupport {m : C(E,V)} [MeasurableSpace (MixLabel m)]
    (ν : Measure (MixLabel m))
    (hm : Measurable (fun a : MixLabel m => a.val)) :
    ∀ᵐ U ∂ν.map (fun a : MixLabel m => a.val), preserves m U := by
  have hs : MeasurableSet {U : (E →L[ℝ] E) | preserves m U} :=
    (isClosed_label m).isClosed.measurableSet
  exact (ae_map_iff hm.aemeasurable hs).2
    (Filter.Eventually.of_forall fun a => a.property)

private lemma mixRight {m : C(E,V)} [MeasurableSpace (MixLabel m)]
    (ν : Measure (MixLabel m))
    (hm : Measurable (fun a : MixLabel m => a.val))
    (ht : ∀ a : MixLabel m, MeasurePreserving (fun b => mixMul a b) ν ν)
    (A : (E →L[ℝ] E)) (hA : preserves m A) :
    MeasurePreserving (fun U => U.comp A)
      (ν.map (fun a : MixLabel m => a.val))
      (ν.map (fun a : MixLabel m => a.val)) := by
  let a : MixLabel m := ⟨A, hA⟩
  have hc : Continuous (fun U : (E →L[ℝ] E) => U * A) :=
    continuous_id.mul continuous_const
  have hr : Measurable (fun U : (E →L[ℝ] E) => U.comp A) :=
    hc.measurable
  refine ⟨hr, ?_⟩
  rw [Measure.map_map hr hm]
  change ν.map ((fun b : MixLabel m => b.val) ∘
    (fun b : MixLabel m => mixMul a b)) =
      ν.map (fun b : MixLabel m => b.val)
  rw [← Measure.map_map hm (ht a).measurable, (ht a).map_eq]

private lemma invariant_average (m : C(E,V)) : Nonempty (InvariantAverage m) := by
  letI : Group (MixLabel m) := mixGroup m
  letI : CompactSpace (MixLabel m) :=
    isCompact_iff_compactSpace.mp (isClosed_label m)
  letI : ContinuousMul (MixLabel m) := ⟨mixMul_continuous m⟩
  letI : IsTopologicalGroup (MixLabel m) :=
    mixTopologicalGroup (MixLabel m)
  letI : MeasurableSpace (MixLabel m) := borel (MixLabel m)
  letI : BorelSpace (MixLabel m) := ⟨rfl⟩
  obtain ⟨ν, hν, ht⟩ := mixHaar (MixLabel m)
  letI : IsProbabilityMeasure ν := hν
  have hm : Measurable (fun a : MixLabel m => a.val) :=
    (show Continuous (fun a : MixLabel m => a.val) from
      continuous_subtypeVal).measurable
  refine ⟨{
    μ := ν.map (fun a : MixLabel m => a.val)
    prob := ?_
    support := mixSupport ν hm
    right := mixRight ν hm ht
  }⟩
  constructor
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

end

theorem average_exists (n : ℕ) : Nonempty (Average n) := by
  let m : C(Flat n,V) := ⟨fun z => ∑ i, z i, by fun_prop⟩
  obtain ⟨A⟩ := invariant_average m
  exact ⟨⟨A.μ, A.prob, A.support, A.right⟩⟩

end Isotropic

end Landau
