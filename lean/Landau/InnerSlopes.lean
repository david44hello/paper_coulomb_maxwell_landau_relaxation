-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Motion
public import Landau.SlopeIntegration
public import Landau.RowVelocity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem last_slope (arc : UnitArc n) (chain : FrameChain n)
    (C : Spectrum) {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    {u v w : Row n} (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u])
    (hw : w ∈ rowSphere [u,v]) :
    level3 C f T u v w ≤ ENNReal.ofReal (Count n) *
      ENNReal.ofReal (rowEnergy C (T ∘ f) u v w) := by
  apply iSup_le
  rintro ⟨a,ha,hc,ho,hp⟩
  obtain ⟨hy,_,_⟩ := arc hw ha hc ho hp
  have h := chain C (stationary_move u) (stationary_move v) hy _ hf.2.1
  have hm := count_pos n
  rw [← ENNReal.ofReal_mul hm.le]
  apply ENNReal.ofReal_le_ofReal
  unfold rowEnergy
  rw [frame_reduced C hu hv hw]
  exact (congrArg (fun r : ℝ => r^2) h).le.trans (velocity_last C _ ha)

set_option maxHeartbeats 400000 in
theorem middle_slope (hn : 4 ≤ n) (arc : UnitArc n) (chain : FrameChain n)
    (C : Spectrum) {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    {u v : Row n} (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u]) :
    level2 C f T u v ≤ ENNReal.ofReal (2*Count n) *
      ∫⁻ w, ENNReal.ofReal (rowEnergy C (T ∘ f) u v w) ∂rowLaw [u,v] := by
  apply iSup_le
  rintro ⟨a,ha,hc,ho,hp⟩
  let y := fun t : ℝ => direction [u] (v + t • a)
  let X := fun t w => assemble C u (y t) (align v (y t) w)
  obtain ⟨hy,hvalid,hsm⟩ := arc hv ha hc ho hp
  have hm := count_pos n
  have hpath : ContDiff ℝ 1 (fun p : ℝ × Row n => align v (y p.1) p.2) :=
    align_path hsm (direction_chart hv hc ho hp)
  have hX : ContDiff ℝ 1 (Function.uncurry X) := by
    have hvec : ContDiff ℝ 1 (fun p : ℝ × Row n => (u,y p.1,align v (y p.1) p.2)) :=
      contDiff_const.prodMk ((hsm.comp contDiff_fst).prodMk hpath)
    have hx := ((assembly_diff (n := n) C).of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hvec
    exact hx
  have := row_probability [u,v]
  have hs : ∀ᵐ w ∂rowLaw [u,v], w ∈ Metric.closedBall (0 : Row n) 1 := by
    simpa [Metric.mem_closedBall] using row_bounded [u,v]
  have hvel : ∀ᵐ w ∂rowLaw [u,v], 1 * (deriv (fun t => (T ∘ f) (X t w)) 0)^2 ≤
      2 * Count n * rowEnergy C (T ∘ f) u v w := by
    filter_upwards [supported_rows n hn _ (.pair hu hv)] with w hw
    have hmove := parallel_move hv.1 hv.2.1 hw.1 (hw.2.2 v (by simp)) hy
    have h := chain C (stationary_move u) hy hmove _ hf.2.1
    rw [one_mul, rowEnergy, frame_reduced C hu hv hw]
    exact (congrArg (fun r : ℝ => r^2) h).le.trans (velocity_middle C _ ha hmove.unit)
  have hb := moving_average hf (isCompact_closedBall _ _) hs X hX zero_le_one
    (by positivity : 0 ≤ 2*Count n) hvel
  rw [ENNReal.ofReal_one,one_mul] at hb
  have he (t : ℝ) : rowMean C f u (y t) = ∫ w, f (X t w) ∂rowLaw [u,v] :=
    mean_two_chart (@rowLaw_isometry) C f hv (hvalid t)
  change ENNReal.ofReal ((deriv (fun t => T (rowMean C f u (y t))) 0)^2) ≤ _
  simp_rw [he]
  exact hb

end Landau
