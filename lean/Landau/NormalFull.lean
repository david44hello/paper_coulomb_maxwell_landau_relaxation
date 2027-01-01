-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.FlatMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

private theorem map_ac_of_preserving {A B : Type}
    [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} {ρ : Measure B} {f : A → B}
    (h : μ ≪ ν) (hf : MeasurePreserving f ν ρ) :
    μ.map f ≪ ρ := by
  intro s hs
  refine measure_mono_null (subset_toMeasurable ρ s) ?_
  rw [Measure.map_apply hf.measurable (measurableSet_toMeasurable ρ s)]
  apply h
  rw [← Measure.map_apply hf.measurable (measurableSet_toMeasurable ρ s),
    hf.map_eq, measure_toMeasurable, hs]

private theorem ac_of_preserving_equiv {A B : Type}
    [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} {μ' ν' : Measure B}
    (e : A ≃ᵐ B) (hμ : MeasurePreserving e μ μ')
    (hν : MeasurePreserving e ν ν') (h : μ' ≪ ν') :
    μ ≪ ν := by
  have hback (m : Measure A) : (m.map e).map e.symm = m := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    have he : (e.symm : B → A) ∘ (e : A → B) = id := by
      funext x
      exact e.symm_apply_apply x
    rw [he, Measure.map_id]
  rw [← hμ.map_eq, ← hν.map_eq] at h
  have hb : MeasurePreserving e.symm (ν.map e) ν :=
    ⟨e.symm.measurable, hback ν⟩
  have hm := map_ac_of_preserving h hb
  rwa [hback μ] at hm

private theorem two_product_ac {A B : Type}
    [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} {μ' ν' : Measure B}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite μ'] [SigmaFinite ν']
    (h : μ ≪ ν) (h' : μ' ≪ ν') :
    μ.prod μ' ≪ ν.prod ν' := by
  first
  | exact h.prod h'
  | intro s hs
    let t := toMeasurable (ν.prod ν') s
    have ht : MeasurableSet t := measurableSet_toMeasurable _ _
    have ht0 : ν.prod ν' t = 0 := by
      exact (measure_toMeasurable _ _).trans hs
    have hz : ∀ᵐ z ∂ν.prod ν', z ∉ t := by
      simpa [ae_iff] using ht0
    have hxy : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν', (x, y) ∉ t := by
      first
      | exact Measure.ae_ae_of_ae_prod hz
      | exact ae_ae_of_ae_prod hz
    refine measure_mono_null (subset_toMeasurable (ν.prod ν') s) ?_
    rw [Measure.prod_apply ht]
    have hzero :
        (fun x => μ' (Prod.mk x ⁻¹' t)) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [h.ae_le hxy] with x hx
      apply h'
      simpa [ae_iff, Set.preimage] using hx
    rw [lintegral_congr_ae hzero, lintegral_zero]

private theorem split_pi_preserving {E : Type} [MeasurableSpace E] (k : ℕ) :
    ∃ e : (Fin (k + 1) → E) ≃ᵐ (E × (Fin k → E)),
      ∀ (m : Measure E) [SigmaFinite m],
        MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) => m))
          (m.prod (Measure.pi (fun _ : Fin k => m))) := by
  classical
  first
  | exact ⟨_, fun m _ =>
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => m)
        (0 : Fin (k + 1))⟩
  | exact ⟨_, fun m _ =>
      measurePreserving_piFinSuccAbove (0 : Fin (k + 1))
        (fun _ : Fin (k + 1) => m)⟩
  | exact ⟨_, fun m _ =>
      measurePreserving_piFinSucc (fun _ : Fin (k + 1) => m)⟩
  | exact ⟨_, fun m _ =>
      Measure.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => m)
        (0 : Fin (k + 1))⟩

private theorem reindex_pi_preserving {ι κ E : Type}
    [Fintype ι] [Fintype κ] [MeasurableSpace E] (e : ι ≃ κ) :
    ∃ T : (ι → E) ≃ᵐ (κ → E),
      ∀ (m : Measure E) [SigmaFinite m],
        MeasurePreserving T (Measure.pi (fun _ : ι => m))
          (Measure.pi (fun _ : κ => m)) := by
  classical
  first
  | exact ⟨_, fun m _ =>
      measurePreserving_piCongrLeft (fun _ : κ => m) e⟩
  | exact ⟨_, fun m _ =>
      measurePreserving_piCongrLeft e (fun _ : κ => m)⟩
  | exact ⟨_, fun m _ =>
      measurePreserving_piCongrLeft (fun _ : ι => m) e⟩
  | exact ⟨_, fun m _ =>
      measurePreserving_piCongrLeft e (fun _ : ι => m)⟩
  | exact ⟨_, fun m _ =>
      Measure.measurePreserving_piCongrLeft (fun _ : κ => m) e⟩

private theorem finite_product_ac {ι E : Type} [Fintype ι]
    [MeasurableSpace E] {μ ν : Measure E} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) :
    (Measure.pi (fun _ : ι => μ)) ≪ (Measure.pi (fun _ : ι => ν)) := by
  classical
  have hfin : ∀ k : ℕ, (Measure.pi (fun _ : Fin k => μ)) ≪
      (Measure.pi (fun _ : Fin k => ν)) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · rw [he, measure_empty]
      · have he : s = univ := by
          apply Set.eq_univ_of_forall
          intro y
          rwa [← Subsingleton.elim x y]
        have hu : (univ : Set (Fin 0 → E)) =
            Set.pi univ (fun _ : Fin 0 => (univ : Set E)) := by
          ext y
          simp [Set.pi]
        rw [he, hu, Measure.pi_pi] at hs
        simp at hs
    | succ k ih =>
      obtain ⟨e, he⟩ := split_pi_preserving (E := E) k
      exact ac_of_preserving_equiv e (he μ) (he ν) (two_product_ac h ih)
  obtain ⟨e, he⟩ :=
    reindex_pi_preserving (E := E) (Fintype.equivFin ι)
  exact ac_of_preserving_equiv e (he μ) (he ν) (hfin (Fintype.card ι))

private theorem basis_volume_preserving {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    MeasurePreserving (fun x : ι → ℝ => ∑ i, x i • b i)
      (volume : Measure (ι → ℝ)) (volume : Measure V) := by
  classical
  have ht : MeasurePreserving
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (volume : Measure (ι → ℝ)) volume := by
    first
    | exact PiLp.volume_preserving_toLp
    | exact PiLp.volume_preserving_toLp ι
    | exact PiLp.volume_preserving_toLp (ι := ι)
  have hb : MeasurePreserving b.repr.symm
      (volume : Measure (EuclideanSpace ℝ ι)) (volume : Measure V) := by
    first
    | exact b.repr.symm.measurePreserving
    | exact LinearIsometryEquiv.measurePreserving b.repr.symm
  have he : (fun x : ι → ℝ => ∑ i, x i • b i) =
      (b.repr.symm : EuclideanSpace ℝ ι → V) ∘
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
    funext x
    first
    | exact (b.repr_symm_apply (WithLp.toLp 2 x)).symm
    | simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
        using b.sum_repr (b.repr.symm (WithLp.toLp 2 x))
  rw [he]
  exact hb.comp ht

private theorem gaussian_basis_ac {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
      (fun x => ∑ i, x i • b i) ≪ (volume : Measure V) := by
  have hr : gaussianReal 0 1 ≪ (volume : Measure ℝ) := by
    first
    | exact gaussianReal_absolutelyContinuous 0 one_ne_zero
    | exact gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hp : (Measure.pi (fun _ : ι => gaussianReal 0 1)) ≪
      (volume : Measure (ι → ℝ)) :=
    finite_product_ac (ι := ι) hr
  exact map_ac_of_preserving hp (basis_volume_preserving b)

private theorem gaussian_V_ac :
    stdGaussian V ≪ (volume : Measure V) := by
  first
  | exact gaussian_basis_ac (stdOrthonormalBasis ℝ V)
  | unfold stdGaussian
    exact gaussian_basis_ac _

theorem gaussian_shell_ac (n : ℕ) :
    (Measure.pi (fun _ : Idx n => stdGaussian V)) ≪
      (Measure.pi (fun _ : Idx n => (volume : Measure V))) := by
  exact finite_product_ac (ι := Idx n) gaussian_V_ac

end Landau
