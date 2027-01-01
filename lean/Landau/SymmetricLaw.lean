-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Conservation
public import Landau.SemigroupSym
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem symmetry_transfer {n : ℕ} {γ : ℝ} {S : Flow n} (hs : Canonical γ S)
    (comm : ∀ (e : Equiv.Perm (Idx n)) (t : ℝ), 0 ≤ t → ∀ u, Integrable u (πN n) →
      S t (fun x => u (x ∘ e)) =ᵐ[πN n] fun x => S t u (x ∘ e))
    {F : Field n} (hg : Good F) {t : ℝ} (ht : 0 ≤ t) : Good (S t F) := by
  have hgen : Generated (form γ) S := hs
  refine ⟨propagated_density hs hg.1 ht, ?_,
    (propagated_finite hs hg.1 hg.2.2 ht).1⟩
  intro e
  exact (comm e t ht F (density_integrable hg.1)).symm.trans
    (hgen.respects t ht (fun x => F (x ∘ e)) F (hg.2.1 e))

private lemma law_graph_congr {n : ℕ} {f g : Field n} {G : Flux n}
    (he : f =ᵐ[πN n] g) (hf : InGraph f G) : InGraph g G := by
  obtain ⟨hmem, hG, u, hu, hlim, hrot⟩ := hf
  refine ⟨MemLp.ae_eq he hmem, hG, u, hu, ?_, hrot⟩
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [he] with x hx
  change (u k x - f x) = (u k x - g x)
  rw [hx]

private lemma law_production_le {n : ℕ} (γ : ℝ) {F G : Field n}
    (he : F =ᵐ[πN n] G) : production γ F ≤ production γ G := by
  have hroot : (fun x => √(F x)) =ᵐ[πN n] (fun x => √(G x)) := by
    filter_upwards [he] with x hx
    exact congrArg Real.sqrt hx
  unfold production
  refine le_iInf fun g => ?_
  exact iInf_le
    (fun z : {Z : Flux n // InGraph (fun x => √(F x)) Z} => cost γ z.val)
    ⟨g.val, law_graph_congr hroot.symm g.property⟩

private lemma law_production_congr {n : ℕ} (γ : ℝ) {F G : Field n}
    (he : F =ᵐ[πN n] G) : production γ F = production γ G := by
  exact le_antisymm (law_production_le γ he) (law_production_le γ he.symm)

private lemma law_h_congr {n : ℕ} {F G : Field n}
    (he : F =ᵐ[πN n] G) : h (πN n) F = h (πN n) G := by
  unfold h H
  apply congrArg (fun a : ℝ => a / Count n)
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun y : ℝ => y * log y) hx

private lemma law_translate (D : ℝ → ℝ≥0∞) (s t : ℝ) :
    (∫⁻ r in Ioc s t, D r ∂volume) =
      ∫⁻ r in Ioc 0 (t - s), D (r + s) ∂volume := by
  have hp : MeasurePreserving (fun x : ℝ => x + s) volume volume :=
    measurePreserving_add_right volume s
  have he : MeasurableEmbedding (fun x : ℝ => x + s) :=
    (MeasurableEquiv.addRight s).measurableEmbedding
  have htrans (f : ℝ → ℝ≥0∞) :
      (∫⁻ r, f r ∂volume) = ∫⁻ r, f (r + s) ∂volume := by
    calc
      _ = ∫⁻ r, f r ∂(Measure.map (fun x : ℝ => x + s) volume) := by
        rw [hp.map_eq]
      _ = _ := by rw [he.lintegral_map]
  rw [← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc,
    htrans ((Ioc s t).indicator D)]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  change (Ioc s t).indicator D (r + s) =
    (Ioc 0 (t - s)).indicator (fun y => D (y + s)) r
  have hmem : r + s ∈ Ioc s t ↔ r ∈ Ioc 0 (t - s) := by
    simp only [mem_Ioc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  by_cases hr : r ∈ Ioc 0 (t - s)
  · simp [Set.indicator, hmem, hr]
  · simp [Set.indicator, hmem, hr]

theorem flow_entropy_core {γ : ℝ}
    (comm : ∀ (n : ℕ), 1 ≤ n → ∀ S : Flow n, Canonical γ S →
      ∀ (e : Equiv.Perm (Idx n)) (t : ℝ), 0 ≤ t → ∀ u, Integrable u (πN n) →
        S t (fun x => u (x ∘ e)) =ᵐ[πN n] fun x => S t u (x ∘ e))
    (initial : ∀ (n : ℕ), 1 ≤ n → ∀ S : Flow n, Canonical γ S →
      ∀ F : Field n, Density (πN n) F → FiniteH (πN n) F →
        ∀ t, 0 < t → ENNReal.ofReal (h (πN n) (S t F)) +
          (∫⁻ s in Ioc 0 t, production γ (S s F) ∂volume) ≤ ENNReal.ofReal (h (πN n) F)) :
    EvolutionLaw γ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm F he hd hf t ht
    obtain ⟨S, hs, hpath⟩ := he
    rw [hpath t ht]
    exact ⟨propagated_density hs hd ht, (propagated_finite hs hd hf ht).1⟩
  · intro m hm F he hg t ht
    obtain ⟨S, hs, hpath⟩ := he
    rw [hpath t ht]
    exact symmetry_transfer hs (comm m hm S hs) hg ht
  · intro m hm F he hd K hc t ht
    exact propagate_cap he hd hc ht
  · intro m hm F he hd hf
    obtain ⟨S, hs, hpath⟩ := he
    have hgen : Generated (form γ) S := hs
    constructor
    · intro t ht
      change 0 ≤ h (πN m) (F t)
      rw [hpath t ht]
      letI : IsProbabilityMeasure (πN m) := gas_probability m
      exact div_nonneg (H_nonneg (propagated_density hs hd ht)) (count_pos m).le
    · intro s t hs0 hst
      have hds := propagated_density hs hd hs0
      have hfs := (propagated_finite hs hd hf hs0).1
      have hdt : 0 < t - s := sub_pos.mpr hst
      have hstart := initial m hm S hs (S s (F 0)) hds hfs (t - s) hdt
      have restart (r : ℝ) (hr : 0 ≤ r) :
          F (r + s) =ᵐ[πN m] S r (S s (F 0)) := by
        rw [hpath (r + s) (add_nonneg hr hs0)]
        exact hgen.comp r s hr hs0 (F 0) (density_integrable hd)
      have hend : F t =ᵐ[πN m] S (t - s) (S s (F 0)) := by
        simpa only [sub_add_cancel] using restart (t - s) hdt.le
      have hI : (∫⁻ r in Ioc s t, production γ (F r) ∂volume) =
          (∫⁻ r in Ioc 0 (t - s), production γ (S r (S s (F 0))) ∂volume) := by
        rw [law_translate (fun r => production γ (F r)) s t]
        apply lintegral_congr_ae
        have hmem : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) (t - s))),
            r ∈ Ioc 0 (t - s) :=
          ae_restrict_mem measurableSet_Ioc
        filter_upwards [hmem] with r hr
        exact law_production_congr γ (restart r hr.1.le)
      change ENNReal.ofReal (h (πN m) (F t)) +
        (∫⁻ r in Ioc s t, production γ (F r) ∂volume) ≤
          ENNReal.ofReal (h (πN m) (F s))
      rw [law_h_congr hend, hI, hpath s hs0]
      exact hstart

end Landau
