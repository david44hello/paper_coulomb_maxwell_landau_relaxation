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

theorem expand_step (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hu : MemLp u 2 (πN n))
    (s : ℝ) {h : ℝ} (hh : 0 < h) :
    increment S h (f + s • u) (f + s • u) / h =
      increment S h f f / h + 2*s * (increment S h f u / h) + s^2 * (increment S h u u / h) := by
  obtain ⟨J, _, _, hp⟩ := th.pair hs h hh
  have hw : MemLp (f + s • u) 2 (πN n) := hf.add (hu.const_smul s)
  obtain ⟨hff, eff⟩ := hp f f hf hf
  obtain ⟨hfu, efu⟩ := hp f u hf hu
  obtain ⟨huu, euu⟩ := hp u u hu hu
  obtain ⟨_, eww⟩ := hp (f + s • u) (f + s • u) hw hw
  have hsum : Integrable (fun z : Gas n × Gas n =>
      (f z.1 - f z.2) * (f z.1 - f z.2) +
        (2*s) * ((f z.1 - f z.2) * (u z.1 - u z.2))) J :=
    hff.add (hfu.const_mul (2*s))
  have hexp :
      2 * increment S h (f + s • u) (f + s • u) =
        2 * increment S h f f + (2*s) * (2 * increment S h f u) +
          s^2 * (2 * increment S h u u) := by
    rw [← eww, ← eff, ← efu, ← euu]
    rw [← integral_const_mul, ← integral_const_mul]
    rw [← integral_add hff (hfu.const_mul (2*s)),
      ← integral_add hsum (huu.const_mul (s^2))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstep :
      increment S h (f + s • u) (f + s • u) =
        increment S h f f + 2*s * increment S h f u + s^2 * increment S h u u := by
    linarith only [hexp]
  rw [hstep]
  ring

end FormSlope

end Landau
