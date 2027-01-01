-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkRecovery
public import Landau.MarkFatou
public import Landau.MarkCutExists
public import Landau.BoundedTarget
public import Landau.BoundedRegime

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {F : Field n} {L C γ : ℝ}

/-- Only the retained entropy is passed by Fatou, so that the discarded
term in the limit always uses the original density. -/
theorem large_master (hC : 0 < C) (hg : γ ≤ 0) (hs : SmoothMaster γ C)
    (hn : 10 ≤ n) (hl : 48 ≤ L) (hf : Good F) {d : ℝ} (hd : atCost γ F d) :
    h (πN n) F ≤ badEntropy F L + C * L ^ (|γ|/2) * d + (C+1) * tail F (L/7) := by
  have hL : 0 < L := by linarith
  have hN := count_pos n
  have hP : 0 < C * L^(|γ|/2) := by positivity
  obtain ⟨ψ,hψ⟩ := mark_cut_exists hL
  obtain ⟨w,b,D,hD,hw,ht,hb⟩ := mark_recovery hg hf.1 hd
  have h := mark_fatou hψ hC.le hf.1 hf.2.2
    (q := fun k => squareData (w k)) (fun k => ⟨(hw k).2.2.1,(hw k).2.2.2.1⟩)
    ht (hb.const_mul (C * L^(|γ|/2))) (by
      intro k
      obtain ⟨hu,hpos,hden,_,hb'⟩ := hw k
      exact (hs _ hn L hl ψ hψ _ hu hpos hden).trans
        (add_le_add (mul_le_mul_of_nonneg_left hb' hP.le) le_rfl))
  rw [markT,average_mark_tail hf] at h
  unfold Landau.h
  rw [div_le_iff₀ hN]
  linarith only [h,mark_integrated hψ hl hf,mul_le_mul_of_nonneg_left hD hP.le]

theorem master_reduction {M : ℝ} (hM : 0 < M) (hm : MaxwellLSI M) (hg : γ ≤ 0)
    (hC : 0 < C) (hs : SmoothMaster γ C) : Master γ (masterConstant M C γ) := by
  have hm' : 0 < M * (11/8:ℝ)^(|γ|/2) := by positivity
  have ha : 0 < masterConstant M C γ := by unfold masterConstant; positivity
  apply master_of_real_bound ha
  intro n hn L hl F hf d hd
  have hL : 0 < L := by linarith
  have hpay : 0 ≤ L^(|γ|/2) * d := mul_nonneg (by positivity) hd.1
  have ht := tail_nonneg hf.1 (L/7)
  by_cases h : 10 ≤ n
  · refine (large_master hC hg hs h hl hf hd).trans ?_
    unfold masterConstant
    linarith only [mul_nonneg (add_nonneg hm'.le zero_le_one) hpay,mul_nonneg hm'.le ht]
  have hbad : 0 ≤ badEntropy F L := by
    unfold badEntropy
    apply div_nonneg _ (count_pos _).le
    apply integral_nonneg_of_ae
    apply ae_restrict_of_ae
    filter_upwards [hf.1.nonneg] with x hx
    exact mul_nonneg hx (le_max_right _ _)
  have hsmall := (small_master hM hg (soft_of_maxwell hM hm hg) hn (by omega) hl hf.1).trans
    (mul_le_mul_of_nonneg_left hd.2 bot_le)
  rw [entropy, if_pos hf.2.2, ← ENNReal.ofReal_mul (by positivity)] at hsmall
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) hd.1)).mp hsmall
  refine hreal.trans ?_
  have htail := mul_nonneg ha.le ht
  unfold masterConstant at htail ⊢
  linarith only [hbad,htail,mul_nonneg (add_nonneg hC.le zero_le_one) hpay]

end Landau
