-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NormalDensity
public import Landau.FluxMeas
public import Landau.RootGrad

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma regularDensity_sq_sqrt {n : ℕ} {f : Field n} {ε : ℝ}
    (he : 0 < ε) (hc : 0 < normalizer f ε) :
    (fun x => (√(regularDensity f ε x)) ^ 2) = regularDensity f ε := by
  funext x
  apply Real.sq_sqrt
  exact (div_pos (add_pos_of_nonneg_of_pos (sq_nonneg (f x)) he) hc).le

theorem bound_regular {n : ℕ} (hn : 4 ≤ n) {C : ℝ} (h : smoothLSI C)
    {f : Field n} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (he : 0 < ε) :
    entropy (regularDensity f ε) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ((normalizer f ε)⁻¹) * cost 0 (rotation f)) := by
  obtain ⟨hc, hd, _⟩ := normal_data hf he
  obtain ⟨hs, hp, hcost⟩ := root_regular hf he hc
  have hsq := regularDensity_sq_sqrt he hc
  have hd' : Density (πN n) (fun x => (√(regularDensity f ε x)) ^ 2) := by
    rw [hsq]
    exact hd
  have hb := h n hn (fun x => √(regularDensity f ε x)) hs hp hd'
  rw [hsq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hcost bot_le)

theorem bound_seven_regular {C R : ℝ} (h : smoothSeven C R)
    {f : Field 5} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (he : 0 < ε) :
    7 * entropy (regularDensity f ε) ≤ ENNReal.ofReal
      (C * log (1 + (normalizer f ε)⁻¹ * (cost 0 (rotation f)).toReal) + R) := by
  obtain ⟨hc, hd, _⟩ := normal_data hf he
  obtain ⟨hs, hp, hcost⟩ := root_regular hf he hc
  have hsq := regularDensity_sq_sqrt he hc
  have hd' : Density (πN 5) (fun x => (√(regularDensity f ε x)) ^ 2) := by
    rw [hsq]
    exact hd
  have hfin : cost 0 (rotation f) ≠ ⊤ :=
    rotation_cost (fun i j => shell_bounded (rotation_cont hf i j) 2)
  have hi : 0 ≤ (normalizer f ε)⁻¹ := inv_nonneg.mpr hc.le
  have hle : cost 0 (rotation (fun x => √(regularDensity f ε x))) ≤
      ENNReal.ofReal ((normalizer f ε)⁻¹ * (cost 0 (rotation f)).toReal) := by
    rw [ENNReal.ofReal_mul hi, ENNReal.ofReal_toReal hfin]
    exact hcost
  have hb := h (fun x => √(regularDensity f ε x)) hs hp hd'
    ((normalizer f ε)⁻¹ * (cost 0 (rotation f)).toReal)
    (mul_nonneg hi ENNReal.toReal_nonneg) hle
  rw [hsq] at hb
  exact hb

end Landau
