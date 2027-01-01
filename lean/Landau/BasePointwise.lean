-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FrameInvariant
public import Landau.BesselTwo
public import Landau.BaseDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem first_component_control (C : Spectrum) {f : Field n}
    (hf : ContDiff ℝ ∞ f) (hconst : FrameConstant C f)
    {u v w : Row n} (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u])
    (hw : w ∈ rowSphere [u,v]) (hmajor : C.second + C.third ≤ C.first) :
    let z := sphereGrad f (assemble C u v w)
    ‖frameGradient C z 0‖^2 ≤ ‖frameGradient C z 1‖^2 + ‖frameGradient C z 2‖^2 := by
  intro z
  have hs := assembled_shell C u v w hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1
  have hz : Tangent (assemble C u v w) z := project_tangent hs _
  let A := frameGradient C z 0
  let B := frameGradient C z 1
  let G := frameGradient C z 2
  let a := firstRemainder u A
  have h₃ := C.full
  have h₂ := h₃.trans C.ordered.1
  have h₁ := h₂.trans C.ordered.2
  have htrace := row_trace C hu hv hw f
  have hdiag := major_projection h₁ h₂.le h₃.le hmajor htrace
  obtain ⟨h1,h2,h3,h4⟩ := remainder_props (z := A) hu.1 hu.2.1 (spatial_center hz.1 _)
  have hmove : √C.first * inner ℝ a A =
      √C.second * inner ℝ a v * inner ℝ u B + √C.third * inner ℝ a w * inner ℝ u G :=
    frame_variation C hf hconst hu hv hw h1 h2
  rw [h3] at hmove
  have hUV : inner ℝ a v ^ 2 + inner ℝ a w ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [real_inner_comm v a, real_inner_comm w a]
    exact two_projection hv.1 hw.1 (hw.2.2 v (by simp)) a
  have hperp := major_perpendicular h₁ h₂.le h₃.le hmajor (sq_nonneg _) hUV hmove
  have hb := two_projection hu.1 hv.1 (hv.2.2 u (by simp)) B
  have hg := two_projection hu.1 hw.1 (hw.2.2 u (by simp)) G
  change ‖A‖^2 ≤ ‖B‖^2 + ‖G‖^2
  change inner ℝ u A ^ 2 ≤ inner ℝ v B ^ 2 + inner ℝ w G ^ 2 at hdiag
  linarith only [hdiag,hperp,hb,hg,h4]

theorem frame_invariant_energy (C : Spectrum) {f : Field n}
    (hf : ContDiff ℝ ∞ f) (hconst : FrameConstant C f)
    {u v w : Row n} (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u])
    (hw : w ∈ rowSphere [u,v]) :
    let x := assemble C u v w
    energy (sphereGrad f x) ≤ 2 * reducedAt x (sphereGrad f x) := by
  intro x
  let z := sphereGrad f x
  have hA := sq_nonneg ‖frameGradient C z 0‖
  have hB := sq_nonneg ‖frameGradient C z 1‖
  have hG := sq_nonneg ‖frameGradient C z 2‖
  change energy z ≤ 2 * reducedAt (assemble C u v w) z
  rw [spatial_energy z C,frame_reduced C hu hv hw]
  have fg (i : Fin 3) : spatialRow z (C.e i) = frameGradient C z i := rfl
  simp only [weightedRows,spatial_component,fg]
  have h1 := (spectrum_bounds C).2.2.2.2.2.2
  have h2 := (spectrum_bounds C).2.2.2.2.2.1
  have hb := mul_le_mul_of_nonneg_right h1 hB
  have hg := mul_le_mul_of_nonneg_right h2 hG
  by_cases hm : C.second + C.third ≤ C.first
  · have h := first_component_control C hf hconst hu hv hw hm
    change ‖frameGradient C z 0‖^2 ≤ ‖frameGradient C z 1‖^2 + ‖frameGradient C z 2‖^2 at h
    have hpos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (spectrum_bounds C).2.2.1.le) hA
    linarith only [h,hpos,hb,hg]
  · have ha : 1 ≤ 3 * C.u := by unfold Spectrum.u; linarith [C.trace]
    linarith only [mul_le_mul_of_nonneg_right ha hA,hb,hg,hA,hB,hG]

end Landau
