-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowJensen
public import Landau.FrameCollinearity
public import Landau.RowSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem supported_rows : RowSupport :=
  frames_supported (@remaining_nonzero)

theorem line_penalty (hn : 4 ≤ n) (C : Spectrum)
    (hb : ∀ z : V, ‖z‖ ^ 2 = inner ℝ (C.e 0) z ^ 2 + inner ℝ (C.e 1) z ^ 2 +
      inner ℝ (C.e 2) z ^ 2)
    (hu : C.u < 1/100) {F : Field n} (hf : positiveSmooth F) :
    ENNReal.ofReal (28/C.u) * ENNReal.ofReal (∫ x, distanceSquare (rowMeanOne C F) x ∂rowLaw []) ≤
      ENNReal.ofReal 56 * three (fun u v w => linePenalty F (assemble C u v w)) := by
  have hs := supported_rows
  have hu' := (spectrum_bounds C).2.2.1
  refine (mul_le_mul_right (first_distance hs hn C hf) _).trans ?_
  unfold three
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal 56) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs n hn _ .nil] with u h1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal 56) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs n hn _ (.single h1)] with v h2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal 56) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs n hn _ (.pair h1 h2)] with w h3
  have he := frame_collinearity C hb h1 h2 h3
  have hmem : assemble C u v w ∈ nearLine n := he.trans_lt hu
  unfold linePenalty distanceSquare
  rw [indicator_of_mem hmem,he,← ENNReal.ofReal_div_of_pos hu',
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith [sq_nonneg (√(F (assemble C u v w))-1)]

end Landau
