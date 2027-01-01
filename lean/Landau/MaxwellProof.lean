-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Base
public import Landau.LineCutoff
public import Landau.FiberEntropy
public import Landau.Approximation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem Cabs_pos : 0 < Cabs := by norm_num [Cabs]

private theorem entropy_combine {m : ℝ} (hm : 6 ≤ m) {E D H B R : ℝ≥0∞}
    (h : H ≤ B + ENNReal.ofReal (1224/m) * E + ENNReal.ofReal 56 * R)
    (hb : B ≤ 3 * D)
    (he : E ≤ ENNReal.ofReal ((m-1)/4) * D)
    (hr : R ≤ ENNReal.ofReal ((36+192*576)/4) * D) :
    H ≤ ENNReal.ofReal Cabs * D := by
  have hp : 0 < m := by linarith
  have hm' : 0 ≤ m-1 := by linarith
  have hcoeff : ENNReal.ofReal (1224/m) * ENNReal.ofReal ((m-1)/4) ≤ ENNReal.ofReal 306 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    linarith
  refine h.trans (le_trans (add_le_add (add_le_add hb (mul_le_mul_right he _))
    (mul_le_mul_right hr _)) ?_)
  rw [← mul_assoc, ← mul_assoc]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_left hcoeff D)) le_rfl).trans ?_
  rw [← add_mul, ← add_mul, show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 56),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact le_rfl

theorem maxwell_smooth_of_fibers (be : RoundBakryEmery) (pc : RoundPoincare)
    (projection : Projected) (hcol : Collinear) (h : RegularEntropy) :
    smoothLSI Cabs := by
  intro n hn f hf hp hd
  have hn' : 2 ≤ n := by omega
  obtain ⟨P,hP⟩ := projection n hn'
  let F := fun x => f x ^ 2
  have hF : positiveSmooth F := ⟨hf.pow 2,fun x => pow_pos (hp x) 2,hd⟩
  have hr : (fun x => √(F x)) = f := funext fun x => Real.sqrt_sq (hp x).le
  have hroot : ContDiff ℝ ∞ (fun x => √(F x)) := hr.symm ▸ hf
  have he := (quadratic_consequences (F := F) hf hroot).2
  have hbase := (P.base hn' be pc hP).1 F hF
  have hm : 6 ≤ Count n := by unfold Count; exact_mod_cast (by omega : 6 ≤ n+2)
  have bound := entropy_combine hm (regular_entropy_transfer h P hn hF)
    (hbase.1.trans hbase.2) he (hcol n hn F hF)
  rw [smooth_production (angular_ibp n) hroot, hr, ← energy_ordered hf] at bound
  exact bound

/-- The remaining Section 2 inputs here are the covariance projection, the Hardy
field and the two inequalities on a single regular fiber. -/
theorem maxwell_of_fibers (be : RoundBakryEmery) (pc : RoundPoincare)
    (projection : Projected) (field : HardyField)
    (hv : RegularVariance) (he : RegularEntropy) :
    BaseEstimates ∧ Hardy ∧ Gap ∧ Collinear ∧ MaxwellLSI Cabs := by
  obtain ⟨χ,hc⟩ := line_cutoff
  have hh := hardy_of_field field
  have h := gap_of_regular hh hc hv (by
    intro n hn
    have hn' : 2 ≤ n := by omega
    obtain ⟨P,hP⟩ := projection n hn'
    refine ⟨P,fun f hf => ?_⟩
    have hb := (P.base hn' be pc hP).2 f hf
    exact hb.1.trans hb.2)
  exact ⟨base_estimates be pc projection,hh,h.1,h.2,
    maxwell_reduce Cabs_pos (maxwell_smooth_of_fibers be pc projection h.2 he)⟩

end Landau
