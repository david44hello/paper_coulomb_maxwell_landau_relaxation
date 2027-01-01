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

private lemma tk_inner_pairing (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = pairing f g := by
  rw [L2.inner_def, pairing]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [hx, hy, Real.inner_apply, mul_comm]

private lemma tk_distance_norm (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    distance f g = ‖hf.toLp f - hg.toLp g‖ := by
  change (eLpNorm (f - g) 2 (πN n)).toReal = ‖(hf.sub hg).toLp (f - g)‖
  rw [Lp.norm_toLp]

theorem norm_identity (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    distance f g ^ 2 = pairing f f + pairing g g - 2 * pairing f g := by
  rw [tk_distance_norm hf hg, norm_sub_sq_real,
    ← tk_inner_pairing hf hf, ← tk_inner_pairing hg hg,
    ← tk_inner_pairing hf hg, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] <;> ring

end TimeStep

end Landau
