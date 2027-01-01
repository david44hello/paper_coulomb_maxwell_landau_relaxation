-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem clock_properties {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ici 0))
    (hp : ∀ s : ℝ, 0 ≤ s → 0 < φ s) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun r : ℝ => ∫ s in (0 : ℝ)..r, φ s) (Icc 0 t) ∧
    0 < ∫ s in (0 : ℝ)..t, φ s := by
  let ψ : ℝ → ℝ := fun s => φ (max 0 s)
  have hmax : Continuous (fun s : ℝ => max 0 s) :=
    continuous_const.max continuous_id
  have hψ : Continuous ψ := by
    rw [← continuousOn_univ]
    exact hc.comp hmax.continuousOn (fun s _ => le_max_left 0 s)
  let F : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, ψ s
  have hF (r : ℝ) : HasDerivAt F (ψ r) r := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hψ.intervalIntegrable 0 r)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt
  have hcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun r => (hF r).continuousAt
  have hmono : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro r
    rw [(hF r).deriv]
    exact hp (max 0 r) (le_max_left 0 r)
  have heq (r : ℝ) (hr : 0 ≤ r) :
      (∫ s in (0 : ℝ)..r, φ s) = F r := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    change φ s = φ (max 0 s)
    rw [max_eq_right hs.1]
  constructor
  · apply hcont.continuousOn.congr
    intro r hr
    exact heq r hr.1
  · rw [heq t ht.le]
    have hzero : F 0 = 0 := by simp [F]
    simpa only [hzero] using hmono ht

theorem clock_power {t δ : ℝ} (ht : 0 ≤ t) (hd : δ < 1) :
    (∫ s in (0 : ℝ)..t, (1 + s) ^ (-δ)) = ((1+t)^(1-δ) - 1)/(1-δ) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ (-δ))]
  rw [add_zero, integral_rpow (Or.inl (show -1 < -δ by linarith))]
  rw [Real.one_rpow, show -δ + 1 = 1 - δ by ring]

end Landau
