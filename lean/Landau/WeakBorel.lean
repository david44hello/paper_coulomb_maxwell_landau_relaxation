-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma weakRoot_aestronglyMeasurable {f : V → ℝ} {g : V → V}
    (hg : WeakRoot f g) : AEStronglyMeasurable g volume := by
  have hcover : (⋃ k : ℕ, Metric.ball (0 : V) (k : ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x (0 : V))
    exact Set.mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr hk⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure V)), ← hcover,
    aestronglyMeasurable_iUnion_iff]
  intro k
  exact (hg.2.1 (k : ℝ)).aestronglyMeasurable

private lemma weakRoot_congr_ae {f : V → ℝ} {g h : V → V}
    (hg : WeakRoot f g) (he : g =ᵐ[volume] h) : WeakRoot f h := by
  refine ⟨hg.1, ?_, ?_⟩
  · intro R
    have hr : g =ᵐ[volume.restrict (Metric.ball (0 : V) R)] h :=
      ae_restrict_of_ae he
    exact (memLp_congr_ae hr).mp (hg.2.1 R)
  · intro φ hφ hc j
    rw [hg.2.2 φ hφ hc j]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [he] with v hv
    exact congrArg (fun w : V => φ v * w j) hv

open MeasureTheory.Measure in
private lemma nlCost_congr_ae (γ : ℝ) (f : V → ℝ) {g h : V → V}
    (he : g =ᵐ[volume] h) : nlCost γ f g = nlCost γ f h := by
  have hnull : volume {v : V | g v ≠ h v} = 0 := ae_iff.mp he
  have hfst : ∀ᵐ z : V × V ∂(volume.prod volume), g z.1 = h z.1 := by
    have hn : (volume.prod volume)
        ({v : V | g v ≠ h v} ×ˢ (Set.univ : Set V)) = 0 := by
      rw [Measure.prod_prod, hnull, zero_mul]
    apply ae_iff.mpr
    refine measure_mono_null ?_ hn
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  have hsnd : ∀ᵐ z : V × V ∂(volume.prod volume), g z.2 = h z.2 := by
    have hn : (volume.prod volume)
        ((Set.univ : Set V) ×ˢ {v : V | g v ≠ h v}) = 0 := by
      rw [Measure.prod_prod, hnull, mul_zero]
    apply ae_iff.mpr
    refine measure_mono_null ?_ hn
    intro z hz
    exact ⟨Set.mem_univ _, hz⟩
  unfold nlCost
  apply congrArg (fun a : ℝ≥0∞ => 2 * a)
  apply lintegral_congr_ae
  filter_upwards [hfst, hsnd] with z hz₁ hz₂
  simp only [hz₁, hz₂]

theorem weak_borel {f : V → ℝ} {g : V → V} (hg : WeakRoot f g) (γ : ℝ) :
    ∃ h : V → V, Measurable h ∧ WeakRoot f h ∧ nlCost γ f h = nlCost γ f g := by
  have hm := weakRoot_aestronglyMeasurable hg
  let h := hm.mk g
  have he : g =ᵐ[volume] h := hm.ae_eq_mk
  exact ⟨h, hm.stronglyMeasurable_mk.measurable, weakRoot_congr_ae hg he,
    nlCost_congr_ae γ f he.symm⟩

end Landau
