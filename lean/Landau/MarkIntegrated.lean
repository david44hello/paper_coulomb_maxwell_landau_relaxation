-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkIntegrable
public import Landau.MarkTailData
public import Landau.MarkTail
public import Landau.MarkEntropyPoint
public import Landau.CoinCharge
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} {F : Field n}

theorem mark_integrated (hc : MarkCut L ψ) (hl : 48 ≤ L) (hf : Good F) :
    H (πN n) F ≤ Count n * badEntropy F L + markH ψ F + Count n * tail F (L/7) := by
  have hN := count_pos n
  haveI := gas_probability n
  let b := fun x => F x * max (log (F x)) 0
  let p := fun t => ψ t ^ 2
  let g := fun (J : Finset (Idx n)) x => sector F p J x * log (sector F p J x)
  have hF : Integrable (fun x => F x * log (F x)) (πN n) := hf.2.2
  have hb : Integrable b (πN n) := by
    refine hF.norm.mono' (hf.1.meas.mul (hf.1.meas.log.max measurable_const)).aestronglyMeasurable ?_
    filter_upwards [hf.1.nonneg] with x hx
    change ‖F x * max (log (F x)) 0‖ ≤ ‖F x * log (F x)‖
    rcases le_total (log (F x)) 0 with h|h
    · rw [max_eq_right h,mul_zero,norm_zero]
      exact norm_nonneg _
    · rw [max_eq_left h]
  have hm := (mark_meas hc hf.1.meas ∅).2.2
  have hg (J) (_ : J ∈ (Finset.univ : Finset (Finset (Idx n)))) :
      Integrable (g J) (πN n) := mark_integrable hc hf.1 hf.2.2 J
  have hsum := integrable_finsetSum _ hg
  have h := integral_mono_ae hF (((hb.indicator hm).add hsum).add (mark_tail_integrable L hf.1))
    (by
      filter_upwards [hf.1.nonneg] with x hx
      exact marked_entropy_point hc x F hx (coin_charge hc hl x))
  rw [integral_add' ((hb.indicator hm).add hsum) (mark_tail_integrable L hf.1),
    integral_add' (hb.indicator hm) hsum, integral_indicator hm, integral_finsetSum _ hg] at h
  have ht := mark_tail_compare (show L/7 ≤ L by linarith) hf.1
  rw [markT,markT,average_mark_tail hf (L/7)] at ht
  unfold badEntropy
  rw [mul_div_cancel₀ _ hN.ne']
  exact h.trans (add_le_add le_rfl ht)

end Landau
