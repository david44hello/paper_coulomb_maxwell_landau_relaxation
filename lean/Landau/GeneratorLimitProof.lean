-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GeneratorLimitStep
public import Landau.GeneratorLimitChoice
public import Landau.GeneratorLimitDivide
public import Landau.GeneratorLimitSum
public import Landau.GeneratorLimitZero
public import Landau.GeneratorLimitNorm
public import Landau.GeneratorLimitTriangle
public import Landau.GeneratorLimitStrong

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

private theorem mt {t : ℝ} (hu : Generated Q U) (ht : 0 ≤ t)
    (hf : MemLp f 2 (πN n)) : MemLp (U t f) 2 (πN n) :=
  (hu.contraction 2 (by norm_num) t ht f hf).1

private theorem fixed_bound (hu : Generated Q U) (hgen : hasGenerator U f G)
    (hg : MemLp g 2 (πN n)) (ht : 0 < t) (he : 0 < η)
    (hG : eLpNorm (G-g) 2 (πN n) ≤ ENNReal.ofReal η)
    (hc : ∀ s : ℝ, 0 ≤ s → s ≤ t →
      eLpNorm (U s g - g) 2 (πN n) ≤ ENNReal.ofReal (2*η)) :
    eLpNorm (U t f - f - t • g) 2 (πN n) ≤ ENNReal.ofReal (t*(4*η)) := by
  obtain ⟨hf,hGm,hlim⟩ := hgen
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ),
      eLpNorm (stepError U f G h) 2 (πN n) ≤ ENNReal.ofReal η :=
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).mono fun _ h => le_of_lt h
  obtain ⟨m,h,hh,rfl,hd⟩ := choose_step ht hsmall
  apply add_steps hu hf hg hh he m
  intro s hs hs'
  have h₀ : MemLp (stepError U f G h) 2 (πN n) :=
    (((mt hu hh.le hf).sub hf).const_smul h⁻¹).sub hGm
  have h₁ := hu.contraction 2 (by norm_num) s hs _ h₀
  have h₂ := hu.contraction 2 (by norm_num) s hs _ (hGm.sub hg)
  rw [eLpNorm_congr_ae (step_increment hu hs hh hf hg hGm)]
  exact step_norm h₁.1 h₂.1 ((mt hu hs hg).sub hg) hh he (h₁.2.trans hd)
    (h₂.2.trans hG) (hc s hs hs'.le)

private theorem close_transfer {Q' : Field n → ℝ≥0∞}
    (hu : Generated Q U) (hs : Generated Q' S) (hf : MemLp f 2 (πN n))
    (hg : MemLp g 2 (πN n)) (ht : 0 < t) (he : 0 < η)
    (h1 : eLpNorm (U t f - f - t • g) 2 (πN n) ≤ ENNReal.ofReal (t*(4*η)))
    (h2 : eLpNorm (U t f - S t f) 2 (πN n) ≤ ENNReal.ofReal (t*η)) :
    eLpNorm (stepError S f g t) 2 (πN n) ≤ ENNReal.ofReal (5*η) := by
  apply step_divide ht he
  have heq (v : Field n) : v - f - t • g = v - (f + t • g) := by abel
  rw [heq] at h1 ⊢
  have hrev : eLpNorm (S t f - U t f) 2 (πN n) ≤ ENNReal.ofReal (t*η) := by
    rw [← neg_sub (U t f) (S t f),eLpNorm_neg]
    exact h2
  rw [show t*(5*η) = t*η + t*(4*η) by ring]
  exact triangle (mt hs ht.le hf) (mt hu ht.le hf) (hf.add (hg.const_smul t))
    (by positivity) (by positivity) hrev h1

/-- Strong convergence uniform on bounded time intervals transfers the
generator relation. Subdivide each time after choosing the approximating flow. -/
theorem pass_to_limit : GeneratorPass := by
  intro n A Q U S hU hS hc f g G hG hg hlim
  have hf := (hG 1 ⟨zero_lt_one,le_rfl⟩).1
  refine ⟨hf,hg,zero_limit ?_⟩
  intro η he
  obtain ⟨T,hT,hgT⟩ := short_interval hS hg he
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht
  have ht0 := ht.1
  have hη := ENNReal.ofReal_pos.mpr he
  have hε₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hε₁ := hlim.eventually (gt_mem_nhds hη)
  have hε₂ := (hc f hf T hT).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (mul_pos ht0 he)))
  have hε₃ := (hc g hg T hT).eventually (gt_mem_nhds hη)
  obtain ⟨ε,hε,hεg,hεf,hεS⟩ := (hε₀.and (hε₁.and (hε₂.and hε₃))).exists
  have hu := hU ε hε
  have htf := le_trans (le_iSup (fun s : Icc (0:ℝ) T =>
    eLpNorm (U ε s.val f - S s.val f) 2 (πN n)) ⟨t,ht0.le,ht.2⟩) (le_of_lt hεf)
  refine close_transfer hu hS hf hg ht0 he (fixed_bound hu (hG ε hε) hg ht0 he
    (le_of_lt hεg) ?_) htf
  intro s hs hst
  have hsg := le_trans (le_iSup (fun v : Icc (0:ℝ) T =>
    eLpNorm (U ε v.val g - S v.val g) 2 (πN n)) ⟨s,hs,hst.trans ht.2⟩) (le_of_lt hεS)
  rw [two_mul]
  exact triangle (mt hu hs hg) (mt hS hs hg) hg he.le he.le hsg (hgT s hs (hst.trans ht.2))

end GeneratorLimit

end Landau
