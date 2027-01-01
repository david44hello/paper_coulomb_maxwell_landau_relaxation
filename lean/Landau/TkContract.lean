-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem contract (hs : Generated Q S) (ht : 0 ≤ t)
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    distance (S t f) (S t g) ≤ distance f g := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hfi : Integrable f (πN n) := hf.integrable one_le_two
  have hgi : Integrable g (πN n) := hg.integrable one_le_two
  have hneg : S t (-g) =ᵐ[πN n] -(S t g) := by
    simpa only [neg_one_smul] using hs.scale t ht (-1 : ℝ) g hgi
  have hsub : S t (f - g) =ᵐ[πN n] S t f - S t g := by
    simp only [sub_eq_add_neg]
    filter_upwards [hs.add t ht f (-g) hfi hgi.neg, hneg] with x hx hy
    exact hx.trans (congrArg (fun z : ℝ => S t f x + z) hy)
  have hfg : MemLp (f - g) 2 (πN n) := hf.sub hg
  have hc := (hs.contraction 2 one_le_two t ht (f - g) hfg).2
  unfold distance
  rw [eLpNorm_congr_ae hsub.symm]
  exact ENNReal.toReal_mono hfg.eLpNorm_lt_top.ne hc

end TimeStep

end Landau
