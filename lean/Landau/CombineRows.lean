-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrbitLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def spectralEnergy (C : Spectrum) (f : Field n) (x : Gas n) : ℝ≥0∞ :=
  ENNReal.ofReal (3*C.u) * componentEnergy (C.e 0) f x +
  ENNReal.ofReal (C.first+C.third) * componentEnergy (C.e 1) f x +
  ENNReal.ofReal (C.first+C.second) * componentEnergy (C.e 2) f x

theorem spectral_measurable (C : Spectrum) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Measurable (spectralEnergy C f) :=
  ((measurable_const.mul (component_measurable _ hf)).add
    (measurable_const.mul (component_measurable _ hf))).add
    (measurable_const.mul (component_measurable _ hf))

theorem spectral_eq (C : Spectrum) (f : Field n) (x : Gas n) :
    spectralEnergy C f x = ENNReal.ofReal (weightedRows C (sphereGrad f x)) := by
  have hu := (spectrum_bounds C).2.2.1
  have h1 := (spectrum_bounds C).1
  have h3 := C.full
  have h2 := h3.trans C.ordered.1
  have h0 : 0 < C.first := by linarith
  have hc0 := component_nonnegative (C.e 0) (sphereGrad f x)
  have hc1 := component_nonnegative (C.e 1) (sphereGrad f x)
  have hc2 := component_nonnegative (C.e 2) (sphereGrad f x)
  unfold spectralEnergy componentEnergy weightedRows
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

theorem spectral_jensen {P : CovarianceLaw n} (h : RowContraction P)
    (C : Spectrum) {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    (ht : ContDiff ℝ ∞ (T ∘ avg P.K f)) {x : Gas n} (hx : x ∈ shell n) :
    spectralEnergy C (T ∘ avg P.K f) x ≤ avgNN P.K (spectralEnergy C (T ∘ f)) x := by
  have hm (i : Fin 3) (c : ℝ) : Measurable (fun y =>
      ENNReal.ofReal c * componentEnergy (C.e i) (T ∘ f) y) :=
    measurable_const.mul (component_measurable _ hf.2.1)
  have hn : Measurable (fun y =>
      ENNReal.ofReal (3*C.u) * componentEnergy (C.e 0) (T ∘ f) y +
      ENNReal.ofReal (C.first+C.third) * componentEnergy (C.e 1) (T ∘ f) y) :=
    (hm _ _).add (hm _ _)
  unfold avgNN spectralEnergy
  rw [lintegral_add_left hn,lintegral_add_left (hm 0 _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc := h f T hf ht x hx
  exact add_le_add (add_le_add (mul_le_mul_right (hc _) _) (mul_le_mul_right (hc _) _))
    (mul_le_mul_right (hc _) _)

end Landau
