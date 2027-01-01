-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ShiftExtension
public import Landau.AverageRadial
public import Landau.DualPair
public import Landau.DualError

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pairing_stepError_tendsto {n : ℕ} {γ : ℝ} {S : Flow n}
    (hs : Canonical γ S) {F v g : Field n}
    (h2 : MemLp F 2 (πN n)) (hv : hasGenerator S v g) :
    Tendsto (fun t : ℝ => pairing F (stepError S v g t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hneg : MemLp (-F) 2 (πN n) := h2.neg
  have hpair (w : Field n) : pairing (-F) w = -pairing F w := by
    simp only [pairing, Pi.neg_apply, neg_mul, integral_neg]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [dual_error hs h2 hv he, dual_error hs hneg hv he] with t hp hm
  have hu := hp 0 le_rfl
  have hl := hm 0 le_rfl
  rw [Generated.start hs] at hu hl
  rw [hpair] at hl
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

private lemma derivative_of_pairing {n : ℕ} {γ : ℝ} {S : Flow n}
    (hs : Canonical γ S) {F v g : Field n}
    (h2 : MemLp F 2 (πN n)) (hv : hasGenerator S v g)
    {M : ℝ → ℝ} (hM : ∀ t : ℝ, 0 ≤ t → M t = pairing F (S t v)) :
    HasDerivWithinAt M (pairing F g) (Ici 0) 0 := by
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun h => ⟨h.le, h.ne'⟩⟩
  have hc : Tendsto (fun _ : ℝ => pairing F g)
      (𝓝[>] (0 : ℝ)) (𝓝 (pairing F g)) := tendsto_const_nhds
  have hlim := hc.add (pairing_stepError_tendsto hs h2 hv)
  rw [add_zero] at hlim
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change pairing F g + pairing F (stepError S v g t) =
    (t - 0)⁻¹ * (M t - M 0)
  rw [sub_zero, hM t ht'.le, hM 0 le_rfl, Generated.start hs,
    pairing_error hs ht' h2 hv.1 hv.2.1, add_sub_cancel_left,
    ← mul_assoc, inv_mul_cancel₀ ht'.ne', one_mul]

theorem derivative_of_moment {n : ℕ} (hn : 2 ≤ n) {k : ℝ} (hk : 2 ≤ k)
    {γ : ℝ} (hl : SemigroupResult γ) {S : Flow n} (hs : Canonical γ S)
    {F : Field n} (hg : Good F) (h2 : MemLp F 2 (πN n)) :
    HasDerivWithinAt (fun t => moment (πN n) (S t F) k)
      (∫ x, F x * drift γ 0 (fun s => s^k) x ∂πN n) (Ici 0) 0 := by
  have hn1 : 1 ≤ n := by omega
  let φ : ℝ → ℝ := fun s => s ^ k
  have hφ : ContDiff ℝ 2 φ := (unshifted_smooth hk).1
  have hgen : hasGenerator S (radial φ) (drift γ 0 φ) :=
    ((hl.2 n hn1).2.2 S hs φ hφ).1
  have hev : evolves γ (fun t => S t F) := by
    refine ⟨S, hs, ?_⟩
    intro t _
    change S t F = S t (S 0 F)
    rw [Generated.start hs]
  have hg0 : Good (S 0 F) := by
    rw [Generated.start hs]
    exact hg
  refine derivative_of_pairing hs h2 hgen ?_
  intro t ht
  have hgt : Good (S t F) :=
    hl.1.symm hn1 (fun t => S t F) hev hg0 t ht
  calc
    moment (πN n) (S t F) k = pairing (S t F) (radial φ) := by
      rw [pairing_radial hgt hφ.continuous]
      unfold moment
      apply integral_congr_ae
      filter_upwards with x
      change ‖x 0‖ ^ (2 * k) * S t F x = (‖x 0‖ ^ 2) ^ k * S t F x
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
    _ = pairing F (S t (radial φ)) :=
      Generated.selfAdjoint hs t ht F (radial φ) h2 hgen.1

end Landau
