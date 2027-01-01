-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MonotoneObjective
public import Landau.RegularRecovery
public import Landau.RegularOrder
public import Landau.RegularFinite
public import Landau.ProxRecovery
public import Landau.ObjectiveLimit
public import Landau.NearMinimum
public import Landau.ResolventComplete

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

/-- Remove the added spherical diffusion using smooth tests for the
upper bound, then recover the full regularized graph norm. -/
theorem decreasing_resolvents {γ ε : ℝ} (hε : 0 < ε)
    (hl : lscForm (n := n) (regularForm γ ε)) :
    resolventLimit (n := n) (fun δ => relaxedForm (ellipticCore γ ε δ)) (regularForm γ ε) := by
  intro t ht f hf u hu v hv
  let A := fun δ => relaxedForm (n := n) (ellipticCore γ ε δ)
  let b := fun δ => objective (A δ) t f (v δ)
  have hu' := hu.finite_form ht
  obtain ⟨g,hg⟩ := regular_finite_graph hu'
  obtain ⟨z,hz,htz,hq⟩ := regular_recovery hε γ hg
  have hm (i) : MemLp (z i) 2 (πN n) := shell_bounded (hz i).continuous 2
  have hlim := objective_limit (t := t) hf hm hu.1 htz hq
  have hub : limsup b (𝓝[>] (0:ℝ)) ≤ objective (regularForm γ ε) t f u :=
    ge_of_tendsto' hlim (fun k => core_upper hε v hv (hz k))
  refine near_minimum _ hu.2.1 b _ ?_ hub
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with δ hδ hδ'
  have hmδ := (hv δ ⟨hδ,le_of_lt hδ'⟩).1
  exact (hu.2.2 (v δ) hmδ).trans (objective_mono (elliptic_order hl _ hmδ))

/-- For increasing collision weights the variational minimizers form a
Cauchy sequence. The lower bound is tested at every fixed regularization. -/
theorem increasing_resolvents {γ : ℝ} (hg : γ ≤ 0)
    (hl : ∀ ε ∈ Ioc (0:ℝ) 1, lscForm (n := n) (regularForm γ ε)) :
    resolventLimit (n := n) (regularForm γ) (form γ) := by
  intro t ht f hf u hu v hv
  let a := objective (form γ) t f u
  let b := fun ε => objective (regularForm γ ε) t f (v ε)
  let z := fun k => v (level k)
  have hm (k) : MemLp (z k) 2 (πN n) := (hv _ (level_range k)).1
  have hd (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) :
      b ε + eLpNorm (u-v ε) 2 (πN n)^2 ≤ a :=
    ((hv ε he).2.2 _ hu.1).trans (objective_mono (singular_dominates hg he u))
  have hb (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) : b ε ≤ a := le_self_add.trans (hd ε he)
  have hseq (i j : ℕ) (hij : i ≤ j) :
      b (level i) + eLpNorm (z j-z i) 2 (πN n)^2 ≤ b (level j) :=
    gap_below_objective hg (level_range i) (level_range j) (level_antitone hij)
      (hv _ (level_range i)) (hv _ (level_range j))
  obtain ⟨w,hw,hwlim⟩ := resolvent_cauchy z hm (fun k => b (level k)) a hu.2.1
    (fun i => hb _ (level_range i)) hseq
  refine upper_from_grid hu.2.1 hb ?_ ?_
  · intro ε he k hk
    have hle : b (level k) ≤ b ε := le_self_add.trans
      (gap_below_objective hg (level_range k) he hk (hv _ (level_range k)) (hv ε he))
    have he' : eLpNorm (v ε-u) 2 (πN n) = eLpNorm (u-v ε) 2 (πN n) := by
      rw [← neg_sub u (v ε), eLpNorm_neg]
    rw [he']
    exact (add_le_add hle le_rfl).trans (hd ε he)
  · refine (hu.minimum w hw).trans ?_
    rw [objective_sup hg t f w]
    refine iSup_le fun k => ?_
    have hb' := objective_lower (t := t) hf hm hw hwlim (hl _ (level_range k))
    refine hb'.trans ?_
    have hle : ∀ᶠ j in atTop, objective (regularForm γ (level k)) t f (z j) ≤
        ⨆ i, b (level i) := by
      filter_upwards [eventually_ge_atTop k] with j hj
      exact le_iSup_of_le j (objective_mono ((monotone_form hg (z j)).1
        (level_range j) (level_range k) (level_antitone hj)))
    simpa only [liminf_const] using liminf_le_liminf hle

end Landau
