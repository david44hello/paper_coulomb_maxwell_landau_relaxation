-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MonotoneObjective

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem resolves_distance {Q : Field n → ℝ≥0∞} {t : ℝ} {f u v : Field n}
    (hu : Resolves Q t f u) (hv : Resolves Q t f v) :
    eLpNorm (v-u) 2 (πN n) = 0 := by
  have h := (hu.2.2 v hv.1).trans (hv.minimum u hu.1)
  have he : eLpNorm (v-u) 2 (πN n)^2 ≤ 0 := by
    exact (ENNReal.add_le_add_iff_left hu.2.1).mp (by simpa only [add_zero] using h)
  simpa using nonpos_iff_eq_zero.mp he

theorem constant_resolvent (Q : Field n → ℝ≥0∞) :
    resolventLimit (fun _ => Q) Q := by
  intro t ht f hf u hu v hv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with ε hp hb
  exact (resolves_distance hu (hv ε ⟨hp,le_of_lt hb⟩)).symm

theorem unique_l2 (tk : TrotterKato n)
    {Q : Field n → ℝ≥0∞} {S U : Flow n} (hs : Generated Q S)
    (hu : Generated Q U) (hr : hasResolvents Q)
    (t : ℝ) (ht : 0 ≤ t) (f : Field n) (hf : MemLp f 2 (πN n)) :
    S t f =ᵐ[πN n] U t f := by
  have h := tk (U := fun _ => S) (fun _ _ => ⟨hs,hr⟩) hu hr (constant_resolvent Q)
  have hl := h f hf (t+1) (by linarith)
  have hz := tendsto_nhds_unique hl tendsto_const_nhds
  have he : eLpNorm (S t f - U t f) 2 (πN n) = 0 := by
    apply le_antisymm _ bot_le
    exact (le_iSup (fun s : Icc (0:ℝ) (t+1) =>
      eLpNorm (S s.val f - U s.val f) 2 (πN n)) ⟨t,ht,by linarith⟩).trans hz.ge
  have ha := (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp he
  filter_upwards [ha] with x hx
  exact sub_eq_zero.mp hx

end Landau
