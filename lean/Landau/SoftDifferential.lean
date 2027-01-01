-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.GeneratorToDerivative
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma pairing_stepError_tendsto {S : Flow n} (hs : Canonical γ S)
    {F v g : Field n} (hF : MemLp F 2 (πN n)) (hv : hasGenerator S v g) :
    Tendsto (fun t : ℝ => pairing F (stepError S v g t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hS : Generated (form γ) S := hs
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  have hδ' := half_pos hδ
  filter_upwards [dual_error hs hF hv hδ', dual_error hs hF.neg hv hδ']
    with t hpos hneg
  have hp := hpos 0 le_rfl
  have hm := hneg 0 le_rfl
  rw [hS.start] at hp hm
  have heq : pairing (-F) (stepError S v g t) =
      -pairing F (stepError S v g t) := by
    simp only [pairing, Pi.neg_apply, neg_mul, integral_neg]
  rw [heq] at hm
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith only [hp, hm, hδ]

private lemma right_slope_tendsto {S : Flow n} (hs : Canonical γ S)
    {u v g : Field n} (hu : MemLp u 2 (πN n)) (hv : hasGenerator S v g)
    {s : ℝ} (h : 0 ≤ s) :
    Tendsto (fun t : ℝ => slope (fun r => pairing (S r u) v) s (s + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (pairing (S s u) g)) := by
  have hS : Generated (form γ) S := hs
  have hw : MemLp (S s u) 2 (πN n) :=
    (hS.contraction 2 (by norm_num) s h u hu).1
  have he : Tendsto
      (fun t : ℝ => pairing (S s u) g + pairing (S s u) (stepError S v g t))
      (𝓝[>] (0 : ℝ)) (𝓝 (pairing (S s u) g + 0)) :=
    tendsto_const_nhds.add (pairing_stepError_tendsto hs hw hv)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change pairing (S s u) g + pairing (S s u) (stepError S v g t) =
    slope (fun r => pairing (S r u) v) s (s + t)
  rw [slope_def_field, add_sub_cancel_left]
  change _ = (pairing (S (s + t) u) v - pairing (S s u) v) / t
  rw [pairing_semigroup hS hu hv.1 h ht'.le,
    pairing_error hS ht' hw hv.1 hv.2.1]
  apply (eq_div_iff ht'.ne').2
  ring

private lemma tendsto_right_shift (s : ℝ) :
    Tendsto (fun t : ℝ => s + t) (𝓝[>] (0 : ℝ)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ha : Tendsto (fun t : ℝ => s + t) (𝓝 (0 : ℝ)) (𝓝 (s + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at ha
    exact ha.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change s + t ≠ s
    exact ne_of_gt (lt_add_of_pos_right s (show 0 < t from ht))

theorem pairing_differentiable (theory : MarkovTheory) {S : Flow n} (hs : Canonical γ S)
    {u v g : Field n} (hu : MemLp u 2 (πN n)) (hv : hasGenerator S v g)
    {s : ℝ} (h : 0 < s) :
    HasDerivAt (fun t => pairing (S t u) v) (pairing (S s u) g) s := by
  have hS : Generated (form γ) S := hs
  let f : ℝ → ℝ := fun t => pairing (S t u) v
  have hd : DifferentiableAt ℝ f s :=
    theory.differentiable hS u v hu hv.1 s h
  have hlim : Tendsto (fun t : ℝ => slope f s (s + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv f s)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp (tendsto_right_shift s)
  have heq : deriv f s = pairing (S s u) g :=
    tendsto_nhds_unique hlim (right_slope_tendsto hs hu hv h.le)
  rw [← heq]
  exact hd.hasDerivAt

end Soft

end Landau
