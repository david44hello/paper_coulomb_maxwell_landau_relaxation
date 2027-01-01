-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem weight_deriv {m ε s u δ : ℝ} {χ : ℝ → ℝ}
    (hm : 0 < m) (he : 0 < ε) (hc : Cutoff δ χ) (hs : u = 1-s/(3*m))
    (hu : u ∈ Icc (0:ℝ) (1/10)) :
    ContDiffAt ℝ 1 (lineWeight m ε χ) s ∧
    deriv (lineWeight m ε χ) s * (12*m*u*(1-u)) =
      2 * deriv χ u * (u/(u+ε)) +
      (2*u/(1-u)-2*u/(u+ε)) * (χ u/(u+ε)) := by
  let f : ℝ → ℝ := fun t => 1 - t / (3 * m)
  let g : ℝ → ℝ := fun t => -(χ t / (t + ε)) / (2 * (1 - t))
  have hfs : f s = u := hs.symm
  have hm₀ : 3 * m ≠ 0 := by positivity
  have hp : 0 < u + ε := add_pos_of_nonneg_of_pos hu.1 he
  have hq : 0 < 1 - u := by linarith [hu.2]
  have hp₀ : u + ε ≠ 0 := hp.ne'
  have hq₀ : 2 * (1 - u) ≠ 0 := by positivity
  have hχ : ContDiff ℝ 1 χ := hc.2.2.1.of_le (by simp)
  have hf : ContDiffAt ℝ 1 f s := by
    exact contDiffAt_const.sub (contDiffAt_id.div contDiffAt_const hm₀)
  have hi : ContDiffAt ℝ 1 (fun t : ℝ => t) u := contDiffAt_id
  have hg : ContDiffAt ℝ 1 g u := by
    exact ((hχ.contDiffAt.div (hi.add contDiffAt_const) hp₀).neg).div
      (contDiffAt_const.mul (contDiffAt_const.sub hi)) hq₀
  constructor
  · have hgf : ContDiffAt ℝ 1 g (f s) := by
      rw [hfs]
      exact hg
    exact hgf.comp s hf
  · have hf' : HasDerivAt f (-(1 / (3 * m))) s := by
      exact ((hasDerivAt_id s).div_const (3 * m)).const_sub 1
    have hgu : HasDerivAt g (deriv g u) (f s) := by
      rw [hfs]
      exact (hg.differentiableAt (by simp)).hasDerivAt
    have hd : deriv (lineWeight m ε χ) s =
        deriv g u * (-(1 / (3 * m))) := by
      exact (hgu.comp s hf').deriv
    have hi' : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have hχ' : HasDerivAt χ (deriv χ u) u :=
      (hχ.differentiable (by simp) u).hasDerivAt
    have hnum := (hχ'.div (hi'.add_const ε) hp₀).neg
    have hden := (hi'.const_sub 1).const_mul 2
    have hg' := hnum.div hden hq₀
    have hdg : deriv g u =
        (-((deriv χ u * (u + ε) - χ u * 1) / (u + ε) ^ 2) *
          (2 * (1 - u)) - (-(χ u / (u + ε))) * (2 * -1)) /
          (2 * (1 - u)) ^ 2 := by
      exact hg'.deriv
    rw [hd, hdg]
    field_simp
    <;> ring

end Landau
