-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Motion
public import Landau.SlopeIntegration
public import Landau.RowVelocity
public import Landau.JointSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

set_option maxHeartbeats 400000 in
theorem outer_slope (hn : 4 ≤ n) (arc : UnitArc n) (chain : FrameChain n)
    (C : Spectrum) {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    {u : Row n} (hu : u ∈ rowSphere []) :
    ENNReal.ofReal C.u * level1 C f T u ≤ ENNReal.ofReal (3*Count n) *
      ∫⁻ p, ENNReal.ofReal (rowEnergy C (T ∘ f) u p.1 p.2) ∂jointRows u := by
  unfold level1 rowSlope
  rw [ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨a,ha,hc,ho,hp⟩
  let y := fun t : ℝ => direction [] (u + t • a)
  let X := fun t (p : Row n × Row n) =>
    assemble C (y t) (align u (y t) p.1) (align u (y t) p.2)
  obtain ⟨hy,hvalid,hsm⟩ := arc hu ha hc ho hp
  have hm := count_pos n
  have hpath : ContDiff ℝ 1 (fun p : ℝ × Row n => align u (y p.1) p.2) :=
    align_path hsm (direction_chart hu hc ho hp)
  have hX : ContDiff ℝ 1 (Function.uncurry X) := by
    have h₁ : ContDiff ℝ 1 (fun p : ℝ × Row n × Row n => (p.1,p.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have h₂ : ContDiff ℝ 1 (fun p : ℝ × Row n × Row n => (p.1,p.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have hvec := (hsm.comp (contDiff_fst (F := Row n × Row n))).prodMk
      ((hpath.comp h₁).prodMk (hpath.comp h₂))
    have hx := ((assembly_diff (n := n) C).of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hvec
    exact hx
  have := joint_probability u
  have hvel : ∀ᵐ p ∂jointRows u, C.u * (deriv (fun t => (T ∘ f) (X t p)) 0)^2 ≤
      3 * Count n * rowEnergy C (T ∘ f) u p.1 p.2 := by
    filter_upwards [joint_admissible hn hu] with p hj
    obtain ⟨hv, hw⟩ := hj
    have hv' := parallel_move hu.1 hu.2.1 hv.1 (hv.2.2 u (by simp)) hy
    have hw' := parallel_move hu.1 hu.2.1 hw.1 (hw.2.2 u (by simp)) hy
    have h := chain C hy hv' hw' _ hf.2.1
    rw [rowEnergy, frame_reduced C hu hv hw]
    exact (congrArg (fun r : ℝ => C.u * r^2) h).le.trans
      (velocity_first C _ ha hv'.unit hw'.unit)
  have hb := moving_average hf (isCompact_closedBall _ _) (joint_bounded u) X hX
    (spectrum_bounds C).2.2.1.le (by positivity : 0 ≤ 3*Count n) hvel
  have he (t : ℝ) : rowMeanOne C f (y t) = ∫ p, f (X t p) ∂jointRows u :=
    mean_one_chart (@rowLaw_isometry) C hf.1.continuous hu (hvalid t)
  change ENNReal.ofReal C.u * ENNReal.ofReal ((deriv (fun t => T (rowMeanOne C f (y t))) 0)^2) ≤ _
  simp_rw [he]
  exact hb

end Landau
