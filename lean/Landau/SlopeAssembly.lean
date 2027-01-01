-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage
public import Landau.SlopeScalar
public import Landau.SlopeDifference
public import Landau.SlopeConvert
public import Landau.SlopeCross
public import Landau.SlopeQuadratic
public import Landau.SlopePairPlane
public import Landau.SlopeOrder
public import Landau.SlopeZero
public import Landau.SlopeMean
public import Landau.SlopeDual

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

private theorem from_right {p : ℝ → ℝ} {b : ℝ} (hd : HasDerivAt p b t) :
    Tendsto (rightSlope p t) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  have ht := hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ ({0} : Set ℝ)ᶜ from fun _ h => ne_of_gt h))
  unfold rightSlope
  simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using ht

private theorem orbit_limit (th : MarkovTheory) (hs : Generated Q S)
    (hu : MemLp u 2 (πN n)) (ht : 0 < t) :
    Tendsto (fun h => increment S h (S t u) (S t u) / h) (𝓝[>] 0)
      (𝓝 (-deriv (scalar S u u) (t+t))) := by
  have hu' : DifferentiableAt ℝ (scalar S u u) (t+t) :=
    th.differentiable hs u u hu hu (t+t) (by linarith)
  refine (from_right hu'.hasDerivAt).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (cross_step hs hu hu ht hh).2.symm

/-- Positive times give finite energy and approximate every L² datum. -/
theorem dense (th : MarkovTheory) (hs : Generated Q S) (u : Field n)
    (hu : MemLp u 2 (πN n)) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ v : Field n, MemLp v 2 (πN n) ∧ Q v ≠ ⊤ ∧ eLpNorm (v-u) 2 (πN n) < ε := by
  have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (htpos.and
    ((hs.strong u hu).eventually (gt_mem_nhds he))).exists
  have hv := (hs.contraction 2 (by norm_num) t (le_of_lt ht) u hu).1
  exact ⟨S t u,hv,(form_of_limit th hs hv (orbit_limit th hs hu ht)).1,ht'⟩

private theorem weak_slope (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) (hfin : Q f ≠ ⊤)
    (planeH : plane Q f g) : slopes S f g := by
  intro u hu t ht
  have hf' : DifferentiableAt ℝ (scalar S f u) t := th.differentiable hs f u hf hu t ht
  let A := deriv (scalar S f u) t
  let B := deriv (scalar S u u) (t+t)
  have cross : Tendsto (fun h => increment S h f (S t u) / h) (𝓝[>] 0) (𝓝 (-A)) := by
    refine (from_right hf'.hasDerivAt).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (cross_step hs hf hu ht hh).1.symm
  have sq := orbit_limit th hs hu ht
  have htu := (hs.contraction 2 (by norm_num) t ht.le u hu).1
  have he : A = scalar S g u t := by
    refine coefficient (B := B) (fun s => ?_)
    have hlim : Tendsto (fun h => increment S h (f + s • S t u) (f + s • S t u) / h)
        (𝓝[>] 0) (𝓝 ((Q f).toReal - 2*s*A - s^2*B)) := by
      rw [show (Q f).toReal - 2*s*A - s^2*B =
        (Q f).toReal + 2*s*(-A) + s^2*(-B) by ring]
      refine (((limit_increment th hs hf hfin).add (cross.const_mul (2*s))).add
        (sq.const_mul (s^2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (expand_step th hs hf htu s hh).symm
    have hv := form_of_limit th hs (hf.add (htu.const_smul s)) hlim
    exact tangent_step hs hf hg hu ht planeH s A B hv.1 hv.2
  rw [← he]
  exact hf'.hasDerivAt

private theorem strong_slope (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (h : slopes S f g) : hasGenerator S f g := by
  refine ⟨hf,hg,?_⟩
  have hz : Tendsto (fun t => tnorm (S t g - g)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tnorm,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hs.strong _ hg)
  have err : Tendsto (fun t => tnorm (stepError S f g t)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
        ha.trans_le ENNReal.toReal_nonneg, ?_⟩
    intro ε he
    have e : 0 < ε/2 := by linarith
    obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hz.eventually (gt_mem_nhds e))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with t ht ht'
    change 0 < t at ht
    change t < δ at ht'
    refine lt_of_le_of_lt (dual_step hs hf hg ht (ε/2) ?_ e) (by linarith)
    intro u hu
    have hc := zero_continuous hs hf hu (fun _ h0 => weak_pair_bound hs hf hu h0)
    refine mean_step _ _ _ _ hc (h _ hu) ht ?_
    intro s hst
    have hle : tnorm (S s g - g) < ε/2 := hd (show s ∈ Ioo 0 δ from
      ⟨hst.1,hst.2.trans ht'⟩)
    exact (weak_pair_bound hs hg hu hst.1.le).trans
      (mul_le_mul_of_nonneg_right hle.le ENNReal.toReal_nonneg)
  have hnn := ENNReal.tendsto_ofReal err
  rw [ENNReal.ofReal_zero] at hnn
  refine hnn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hmem : MemLp (stepError S f g t) 2 (πN n) :=
    (((hs.contraction 2 (by norm_num) t (le_of_lt ht) f hf).1.sub hf).const_smul t⁻¹).sub hg
  exact ENNReal.ofReal_toReal hmem.eLpNorm_ne_top

theorem generator (th : MarkovTheory) : ClosureForm.FormGenerator := by
  intro m Q S hs f g hf hg hq hp
  exact strong_slope hs hf hg (weak_slope th hs hf hg hq hp)

end FormSlope

end Landau
