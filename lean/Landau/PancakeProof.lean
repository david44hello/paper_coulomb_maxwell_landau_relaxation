-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProduction
public import Landau.ClusterInside
public import Landau.ClusterOutsideLoss
public import Landau.ClusterMomentConclusion
public import Landau.ClusterSmallPower
public import Landau.ClusterDriftScale
public import Landau.ClusterDriftTotal
public import Landau.ClusterGroup
public import Landau.ClusterPointScale
public import Landau.GeneratorToDerivative
public import Landau.SemigroupProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
open Cluster Peel

/-- One thin cluster suffices. The unobserved velocities carry the residual
momentum and energy. The constants survive permutation averaging. -/
theorem cluster_family (proj : ProjectionLaw) {k : ℝ} (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → kStar α < k →
      SemigroupResult (-2-α) → ClusterFamily α k C := by
  obtain ⟨a,c,ha0,ha1,hc,hin⟩ := inside_gain hk
  obtain ⟨W,hW,hout⟩ := outside_loss proj hk
  obtain ⟨D,hD,hdiss⟩ := production_uniform proj ha0
  obtain ⟨M,hM,hmoment⟩ := candidate_power proj hk
  refine ⟨M+D,add_pos hM hD,?_⟩
  intro α ha ha' hka hsemi
  obtain ⟨d,hd,hblow⟩ := drift_blowup ha ha' hka hc hW
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp
    ((regime_limit ha ha' hka ha0 ha1).and hblow)
  refine ⟨d,max 1 r₀,hd,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro R hR n hN
  obtain ⟨⟨h,hp,hp1,hlog⟩,hscale⟩ := hr₀ R ((le_max_right ..).trans hR)
  obtain ⟨A,hA⟩ := group_exists h.large hN
  obtain ⟨m,hm,⟨r⟩⟩ := group_frame h.large hA
  obtain ⟨ν,hpol⟩ := proj (by omega : 2 ≤ m) r
  obtain ⟨f,hf⟩ := profile_exists h
  have hz := packet_mass hpol h hA hf hlog
  have hZ := (exp_pos _).trans_le hz
  obtain ⟨hs,hfpos,hgood,_,hent⟩ := candidate_data hf hp hp1 hz
  have hR0 := h.bounds.1
  have hδ := h.thin
  have hn : 2 ≤ n := by have := r.size; omega
  have hnorm := (pancake_scaling ha ha' hka hR0).1
  refine ⟨candidate A f (admixture k R),hs,fun x _ => hfpos x,hgood,
    fun x => mix_cap_at _ hp hp1 (Real.one_le_exp (by unfold Count; positivity)) x
      (fun e => scaled_cap hf hz (x ∘ e)),hent,
    (hmoment hpol h hA hf hp hp1 hnorm hZ hgood).trans (le_add_of_nonneg_right hD.le),
    (hdiss α k ha ha' hka hpol h hA hf hp hp1 hZ).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hM.le)),?_,?_⟩
  · obtain ⟨S,hS,_⟩ := (hsemi.2 n (by omega)).2.1
    exact ⟨S,hS⟩
  intro S hS
  refine ⟨((hsemi.2 n (by omega)).2.2 S hS _ (unshifted_smooth (by linarith : 2 ≤ k)).1).1,
    derivative_of_moment hn (by linarith : 2 ≤ k) hsemi hS hgood
    (shell_bounded hs.continuous 2),?_⟩
  have hb := hscale n A hA
  rw [mul_div_assoc (admixture k R)] at hb
  apply hb.trans
  apply limit_candidate hf hk hp hZ hS ((hsemi.2 n (by omega)).2.2 S hS)
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (a * thickness α k R)^2 by positivity)]
    with ε he
  exact drift_total hf hA hk he.1 (by positivity) (by positivity)
    (hin α ha ha' hpol h hA hf he.1 he.2) (hout hpol h hA hf ha ha' he.1)

/-- Proposition 4.5 with a common upper bound for all allowed interaction exponents.
The inputs are the projection law and those of the canonical semigroup lemma. -/
theorem pancake_uniform (proj : ProjectionLaw) (fr : ClosureForm.FormRepresentation)
    (theory : MarkovTheory)
    {k : ℝ} (hk : 5 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → kStar α < k →
      ClusterFamily α k C ∧ Tendsto (fun R : ℝ => R^(2*α*(k-kStar α)/(2+α))) atTop atTop := by
  obtain ⟨C,hC,hfam⟩ := cluster_family proj hk.le
  refine ⟨C,hC,?_⟩
  intro α ha ha' hka
  have hs := landau_semigroup fr theory (γ := -2-α) (by linarith) (by linarith)
  exact ⟨hfam α ha ha' hka hs,(cluster_power ha ha' hka).2.2⟩

/-- The fixed-exponent formulation follows from pancake_uniform. -/
theorem pancake_counterexample (proj : ProjectionLaw) (fr : ClosureForm.FormRepresentation)
    (theory : MarkovTheory)
    {α k : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k) :
    Pancake α k ∧ Tendsto (fun R : ℝ => R^(2*α*(k-kStar α)/(2+α))) atTop atTop := by
  obtain ⟨C,hC,hfam⟩ := pancake_uniform proj fr theory (cluster_size ha ha' hk).1
  obtain ⟨⟨c,R₀,hc,hr,hfam'⟩,ht⟩ := hfam α ha ha' hk
  refine ⟨⟨C,c,R₀,hC,hc,hr,?_⟩,ht⟩
  intro R hR n hn
  obtain ⟨F,hf,hpos,hgood,hcap,hent,hm,hprod,_,hb⟩ := hfam' R hR n hn
  refine ⟨F,hf,hpos,hgood,?_,hent,hm,hprod,fun S hs => (hb S hs).2⟩
  unfold Capped
  rw [one_mul]
  exact ae_of_all _ hcap

end Landau
