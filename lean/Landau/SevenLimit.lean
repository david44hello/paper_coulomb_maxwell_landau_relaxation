-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.EntropyBasic
public import Landau.Closure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma seven_liminf_bound {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ᶠ k in atTop, 7 * a k ≤ b) :
    7 * liminf a atTop ≤ b := by
  have h0 : (7 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (7 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have ha : a ≤ᶠ[atTop] (fun _ => (7 : ℝ≥0∞)⁻¹ * b) := by
    filter_upwards [h] with k hk
    have hm := mul_le_mul_of_nonneg_left hk
      (show 0 ≤ (7 : ℝ≥0∞)⁻¹ from bot_le)
    rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul] at hm
    exact hm
  have hl : liminf a atTop ≤ (7 : ℝ≥0∞)⁻¹ * b := by
    simpa only [liminf_const] using (liminf_le_liminf ha)
  have hm := mul_le_mul_of_nonneg_left hl
    (show (0 : ℝ≥0∞) ≤ 7 from bot_le)
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul] at hm
  exact hm

theorem seven_of_smooth {C R : ℝ} (hc : 0 < C) (hs : smoothSeven C R)
    (ha : Approximable 5) : Seven C R := by
  intro F hF d hd hp
  have hcont : ContinuousAt (fun x : ℝ => C * log (1 + x) + R) d := by
    fun_prop (disch := linarith)
  have ht : Tendsto (fun x : ℝ => C * log (1 + x) + R)
      (𝓝[>] d) (𝓝 (C * log (1 + d) + R)) :=
    hcont.continuousWithinAt
  have ht' : Tendsto (fun x : ℝ => ENNReal.ofReal (C * log (1 + x) + R))
      (𝓝[>] d) (𝓝 (ENNReal.ofReal (C * log (1 + d) + R))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ht
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change d < y at hy
  have hp' : production 0 F < ENNReal.ofReal y :=
    hp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt hy)).2 hy)
  unfold production at hp'
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hp'
  obtain ⟨q, u, hu, hlim, hq, _, hseven⟩ := ha F hF g.val g.property
  refine (mul_le_mul_of_nonneg_left hq
    (show (0 : ℝ≥0∞) ≤ 7 from bot_le)).trans ?_
  apply seven_liminf_bound
  filter_upwards [hlim.eventually (gt_mem_nhds hg)] with k hk
  change ENNReal.ofReal (u k) < ENNReal.ofReal y at hk
  have huy : u k ≤ y := by
    by_contra! h
    exact (not_le_of_gt hk) (ENNReal.ofReal_le_ofReal h.le)
  have hlog : log (1 + u k) ≤ log (1 + y) :=
    Real.log_le_log (by linarith [hu k]) (add_le_add le_rfl huy)
  exact (hseven C R rfl hs k).trans
    (ENNReal.ofReal_le_ofReal
      (add_le_add (mul_le_mul_of_nonneg_left hlog hc.le) le_rfl))

end Landau
