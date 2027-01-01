-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LiftAction
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Two flows that agree on a square integrable G differ at F by at most
twice the L¹ distance from F to G. -/
private lemma l1_gap {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n}
    (hs : Generated Q S) (hu : Generated Q U)
    (t : ℝ) (ht : 0 ≤ t)
    {F G : Field n} (hf : Integrable F (πN n)) (hg : Integrable G (πN n))
    (hSU : S t G =ᵐ[πN n] U t G) :
    eLpNorm (S t F - U t F) 1 (πN n) ≤
      eLpNorm (F - G) 1 (πN n) + eLpNorm (F - G) 1 (πN n) := by
  have hd : Integrable (F - G) (πN n) := hf.sub hg
  have hm : MemLp (F - G) 1 (πN n) := memLp_one_iff_integrable.mpr hd
  have e : F - G + G = F := sub_add_cancel F G
  have hS := hs.add t ht (F - G) G hd hg
  have hU := hu.add t ht (F - G) G hd hg
  rw [e] at hS hU
  have cS := hs.contraction 1 le_rfl t ht (F - G) hm
  have cU := hu.contraction 1 le_rfl t ht (F - G) hm
  have key : S t F - U t F =ᵐ[πN n] S t (F - G) - U t (F - G) := by
    filter_upwards [hS, hU, hSU] with x h1 h2 h3
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
    linarith
  have tri : eLpNorm (S t (F - G) - U t (F - G)) 1 (πN n) ≤
      eLpNorm (S t (F - G)) 1 (πN n) + eLpNorm (U t (F - G)) 1 (πN n) := by
    first
      | exact eLpNorm_sub_le le_rfl
      | exact eLpNorm_sub_le cS.1.aestronglyMeasurable cU.1.aestronglyMeasurable le_rfl
  rw [eLpNorm_congr_ae key]
  exact tri.trans (add_le_add cS.2 cU.2)

theorem uniqueness_l1 {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n}
    (hs : Generated Q S) (hu : Generated Q U)
    (t : ℝ) (ht : 0 ≤ t)
    (he : ∀ f : Field n, MemLp f 2 (πN n) → S t f =ᵐ[πN n] U t f)
    {F : Field n} (hf : Integrable F (πN n)) : S t F =ᵐ[πN n] U t F := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have hF : MemLp F 1 (πN n) := memLp_one_iff_integrable.mpr hf
  have hmS : AEStronglyMeasurable (S t F) (πN n) :=
    (hs.contraction 1 le_rfl t ht F hF).1.aestronglyMeasurable
  have hmU : AEStronglyMeasurable (U t F) (πN n) :=
    (hu.contraction 1 le_rfl t ht F hF).1.aestronglyMeasurable
  have hmD : AEStronglyMeasurable (S t F - U t F) (πN n) := hmS.sub hmU
  have hzero : eLpNorm (S t F - U t F) 1 (πN n) = 0 := by
    by_contra h0
    obtain ⟨g, hgF, hg1⟩ := hF.exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.one_ne_top (ENNReal.half_pos h0).ne'
    have hg2 : MemLp (⇑g) 2 (πN n) := g.memLp_of_isFiniteMeasure 2 (πN n)
    have hgap := l1_gap hs hu t ht hf (memLp_one_iff_integrable.mp hg1) (he (⇑g) hg2)
    have hlt := lt_of_le_of_lt hgap (ENNReal.add_lt_add hgF hgF)
    rw [ENNReal.add_halves] at hlt
    exact lt_irrefl _ hlt
  have hae : S t F - U t F =ᵐ[πN n] 0 := by
    first
      | exact (eLpNorm_eq_zero_iff one_ne_zero).mp hzero
      | exact (eLpNorm_eq_zero_iff hmD one_ne_zero).mp hzero
  filter_upwards [hae] with x hx
  simp only [Pi.sub_apply, Pi.zero_apply] at hx
  linarith

end Landau
