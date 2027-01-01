-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EvolutionProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {F : Field n}

private theorem distance_l1 (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f g : Field n} (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    eLpNorm (S t f - S t g) 1 (πN n) ≤ eLpNorm (f - g) 1 (πN n) := by
  have hfg := memLp_one_iff_integrable.mpr (hf.sub hg)
  have he : S t (f-g) =ᵐ[πN n] S t f - S t g := by
    have hn := hs.scale t ht (-1) g hg
    simp only [neg_one_smul] at hn
    simp only [sub_eq_add_neg]
    filter_upwards [hs.add t ht f (-g) hf hg.neg, hn] with x hx hy
    simpa only [Pi.add_apply,hy] using hx
  rw [← eLpNorm_congr_ae he]
  exact (hs.contraction 1 le_rfl t ht _ hfg).2

private theorem time_l1 (hs : Generated Q S) (hd : Density (πN n) F) (hh : FiniteH (πN n) F)
    (t : ℝ) :
    Tendsto (fun r => eLpNorm (S (max r 0) F - S (max t 0) F) 1 (πN n)) (𝓝 t) (𝓝 0) := by
  obtain ⟨G,hG,hL,_⟩ := bounded_approximation hd hh
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,?_⟩
  intro a ha
  have ht := (hL.add hL).eventually (gt_mem_nhds (show (0:ℝ≥0∞) + 0 < a by simpa))
  obtain ⟨k,hk⟩ := ht.exists
  let e := eLpNorm (G k - F) 1 (πN n)
  have hlim := ((strong_time hs (hG k).2.2 t).const_add e).add_const e
  have hlo : e + 0 + e < a := by rw [add_zero]; exact hk
  have hi := density_integrable (hG k).1
  have hf := density_integrable hd
  filter_upwards [hlim.eventually (gt_mem_nhds hlo)] with r hr
  have he : ∀ r : ℝ, eLpNorm (S (max r 0) (G k) - S (max r 0) F) 1 (πN n) ≤ e :=
    fun r => distance_l1 hs (le_max_right r 0) hi hf
  have h₁ : eLpNorm (S (max r 0) F - S (max r 0) (G k)) 1 (πN n) ≤ e := by
    rw [eLpNorm_sub_comm]
    exact he r
  have tri (p q v : Field n) : eLpNorm (p-v) 1 (πN n) ≤
      eLpNorm (p-q) 1 (πN n) + eLpNorm (q-v) 1 (πN n) := by
    simpa only [sub_add_sub_cancel] using
      (eLpNorm_add_le (μ := πN n) (f := p-q) (g := q-v) (p := 1) le_rfl)
  exact lt_of_le_of_lt ((tri _ (S (max t 0) (G k)) _).trans
    (add_le_add ((tri _ (S (max r 0) (G k)) _).trans (add_le_add h₁ le_rfl)) (he t))) hr

theorem production_measurable {γ : ℝ} (hs : Canonical γ S)
    (hd : Density (πN n) F) (hh : FiniteH (πN n) F) :
    Measurable (fun t : ℝ => production γ (S (max t 0) F)) := by
  simp only [← rate_singular]
  apply sequential_lsc_measurable
  intro t g hg
  have h (s : ℝ) := propagated_density hs hd (le_max_right s (0:ℝ))
  exact generated_rate_lsc hs (F := fun k => S (max (g k) 0) F)
    (fun k => h (g k)) (h t) ((time_l1 hs hd hh t).comp hg)

end Landau
