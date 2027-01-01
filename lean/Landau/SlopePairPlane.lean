-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

theorem tangent_step (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hg : MemLp g 2 (πN n)) (hu : MemLp u 2 (πN n))
    (ht : 0 < t) (hplane : plane Q f g) (s A B : ℝ)
    (hfin : Q (f + s • S t u) ≠ ⊤)
    (hval : (Q (f + s • S t u)).toReal = (Q f).toReal - 2*s*A - s^2*B) :
    0 ≤ -2*s*A - s^2*B + 2*s*(scalar S g u t) := by
  have hSu : MemLp (S t u) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) t ht.le u hu).1
  have hv : MemLp (f + s • S t u) 2 (πN n) :=
    hf.add (hSu.const_smul s)
  have h := hplane (f + s • S t u) hv hfin
  have hpair :
      (∫ x, g x * ((f + s • S t u) x - f x) ∂πN n) =
        s * scalar S g u t := by
    unfold scalar pairing
    rw [hs.selfAdjoint t ht.le g u hg hu, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hval, hpair] at h
  linarith only [h]

end FormSlope

end Landau
