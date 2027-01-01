-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem schur_regular (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hc : ContDiff ℝ 2 c) (hr : ContDiff ℝ 2 r) (hs : ContDiff ℝ 2 s)
    (hh : ContDiff ℝ 2 h) (t : ℝ) (hm : minor b c h x t ≠ 0) :
    ContDiffAt ℝ 2 (schur a b c r s h) (x,t) := by
  have hfst : ContDiff ℝ 2 (fun p : Gas n × ℝ => p.1) :=
    contDiff_fst
  have hsnd : ContDiff ℝ 2 (fun p : Gas n × ℝ => p.2) :=
    contDiff_snd
  have hminor : ContDiff ℝ 2
      (fun p : Gas n × ℝ => minor b c h p.1 p.2) := by
    unfold minor
    simp only [pow_two]
    exact ((hsnd.sub (hb.comp hfst)).mul (hsnd.sub (hc.comp hfst))).sub
      ((hh.comp hfst).mul (hh.comp hfst))
  have hD : ContDiffAt ℝ 2
      (fun p : Gas n × ℝ => minor b c h p.1 p.2) (x, t) :=
    hminor.contDiffAt
  have ht : ContDiffAt ℝ 2 (fun p : Gas n × ℝ => p.2) (x, t) :=
    hsnd.contDiffAt
  have liftField (f : Field n) (hf : ContDiff ℝ 2 f) :
      ContDiffAt ℝ 2 (fun p : Gas n × ℝ => f p.1) (x, t) :=
    (hf.comp hfst).contDiffAt
  have htwo : ContDiffAt ℝ 2 (fun _ : Gas n × ℝ => (2 : ℝ)) (x, t) :=
    contDiffAt_const
  have hR := liftField r hr
  have hS := liftField s hs
  have h₁ := (hR.mul hR).mul ((ht.sub (liftField c hc)).div hD hm)
  have h₂ := (hS.mul hS).mul ((ht.sub (liftField b hb)).div hD hm)
  have h₃ := (hR.mul hS).mul ((htwo.mul (liftField h hh)).div hD hm)
  unfold schur
  exact ht.sub ((((liftField a ha).add h₁).add h₂).add h₃)

end Variation

end Landau
