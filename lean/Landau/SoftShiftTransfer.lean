-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.ApproxDensity
public import Landau.L1Approx

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma action_norm_eq {n : ℕ} {f : Field n}
    (hf : Integrable f (πN n)) :
    (∫ x, ‖f x‖ ∂πN n) = (eLpNorm f 1 (πN n)).toReal := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  · exact integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable
  · exact hf.aestronglyMeasurable

private lemma action_test_bound {n : ℕ} {v : Field n}
    (hv : MemLp v ⊤ (πN n)) :
    ∃ B : ℝ, ∀ᵐ x ∂πN n, ‖v x‖ ≤ B := by
  refine ⟨(eLpNorm v ⊤ (πN n)).toReal, ?_⟩
  have hess : ∀ᵐ x ∂πN n, ‖v x‖ₑ ≤ eLpNorm v ⊤ (πN n) := by
    rw [eLpNorm_exponent_top] <;> first
      | exact enorm_ae_le_eLpNormEssSup v (πN n)
      | exact hv.aestronglyMeasurable
  filter_upwards [hess] with x hx
  simpa using ENNReal.toReal_mono hv.eLpNorm_lt_top.ne hx

private lemma action_pairing_limit {n : ℕ} {v : Field n} {B : ℝ}
    (hv : AEStronglyMeasurable v (πN n))
    (hB : ∀ᵐ x ∂πN n, ‖v x‖ ≤ B)
    {U : ℕ → Field n} {u : Field n}
    (hU : ∀ k, Integrable (U k) (πN n))
    (hu : Integrable u (πN n))
    (hd : Tendsto (fun k => ∫ x, ‖(U k - u) x‖ ∂πN n) atTop (𝓝 0)) :
    Tendsto (fun k => pairing (U k) v) atTop (𝓝 (pairing u v)) := by
  have hi (f : Field n) (hf : Integrable f (πN n)) :
      Integrable (fun x => f x * v x) (πN n) := by
    refine (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul hv) ?_
    filter_upwards [hB] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hlim : Tendsto
      (fun k => (∫ x, ‖(U k - u) x‖ ∂πN n) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hd.mul_const B
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  unfold pairing
  rw [← integral_sub (hi (U k) (hU k)) (hi u hu), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae ((hi (U k) (hU k)).sub (hi u hu)).norm
    (((hU k).sub hu).norm.mul_const B) ?_
  filter_upwards [hB] with x hx
  change ‖U k x * v x - u x * v x‖ ≤ ‖U k x - u x‖ * B
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

private lemma lift_pairing_limit {v : Field n} (hv : MemLp v ⊤ (πN n))
    {U : ℕ → Field n} {u : Field n}
    (hU : ∀ i, Integrable (U i) (πN n))
    (hu : Integrable u (πN n))
    (hd : Tendsto (fun i => eLpNorm (U i - u) 1 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun i => pairing (U i) v) atTop (𝓝 (pairing u v)) := by
  obtain ⟨B,hB⟩ := action_test_bound hv
  apply action_pairing_limit hv.aestronglyMeasurable hB hU hu
  have ht := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hd
  rw [ENNReal.toReal_zero] at ht
  exact ht.congr (fun i => (action_norm_eq ((hU i).sub hu)).symm)

private lemma lift_map_integrable {S : Flow n} {Q : Field n → ℝ≥0∞}
    (hs : Generated Q S) {T : ℝ} (hT : 0 ≤ T)
    {u : Field n} (hu : Density (πN n) u) :
    Integrable (S T u) (πN n) := by
  exact memLp_one_iff_integrable.mp
    (hs.contraction 1 le_rfl T hT u
      (memLp_one_iff_integrable.mpr (density_integrable hu))).1

theorem lift_moment (S : Flow n) (hs : Canonical γ S) (v : Field n)
    (hv : MemLp v ⊤ (πN n)) (T : ℝ) (hT : 0 ≤ T)
    {f : Field n} (hd : Density (πN n) f) (hh : FiniteH (πN n) f)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Ici 0))
    (h : ∀ F : Field n, Density (πN n) F → FiniteH (πN n) F →
      MemLp F 2 (πN n) → pairing (S T F) v ≤ 2*pairing F v + g (Landau.h (πN n) F)) :
    pairing (S T f) v ≤ 2*pairing f v + g (Landau.h (πN n) f) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hs' : Generated (form γ) S := hs
  obtain ⟨F, _, _, _, _, _, _, hF, hL, hH⟩ := truncated_approx hd hh
  have hden (i : ℕ) : Density (πN n) (F i) := (hF i).1
  have hpair : Tendsto (fun i => pairing (F i) v) atTop (𝓝 (pairing f v)) :=
    lift_pairing_limit hv
      (fun i => density_integrable (hden i)) (density_integrable hd) hL
  have hSL :
      Tendsto (fun i => eLpNorm (S T (F i) - S T f) 1 (πN n)) atTop (𝓝 0) :=
    initial_pass hs' hden hd hL hT
  have hSpair :
      Tendsto (fun i => pairing (S T (F i)) v) atTop (𝓝 (pairing (S T f) v)) :=
    lift_pairing_limit hv (U := fun i => S T (F i)) (u := S T f)
      (fun i => lift_map_integrable hs' hT (hden i))
      (lift_map_integrable hs' hT hd) hSL
  have hent :
      Tendsto (fun i => Landau.h (πN n) (F i)) atTop
        (𝓝 (Landau.h (πN n) f)) := by
    unfold Landau.h
    exact hH.div_const (Count n)
  have hnonneg (u : Field n) (hu : Density (πN n) u) :
      Landau.h (πN n) u ∈ Ici 0 := by
    change 0 ≤ H (πN n) u / Count n
    exact div_nonneg (H_nonneg hu) (by unfold Count; positivity)
  have hwithin :
      Tendsto (fun i => Landau.h (πN n) (F i)) atTop
        (𝓝[Ici 0] (Landau.h (πN n) f)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hent, Eventually.of_forall fun i => hnonneg (F i) (hden i)⟩
  have hglim :
      Tendsto (fun i => g (Landau.h (πN n) (F i))) atTop
        (𝓝 (g (Landau.h (πN n) f))) :=
    (hg _ (hnonneg f hd)).tendsto.comp hwithin
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hSpair ((htwo.mul hpair).add hglim)
    (Eventually.of_forall fun i =>
      h (F i) (hden i) (hF i).2.1 (hF i).2.2)

end Soft

end Landau
