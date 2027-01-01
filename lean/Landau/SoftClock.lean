-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma clock_comparison {F f H : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : 0 < t) (hbal : Balance H D)
    (hc : ContinuousOn F (Icc 0 t)) (hf : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt F (f s) s)
    (he : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (f s) ≤ D s) :
    F t - F 0 ≤ H 0 := by
  have hint : IntervalIntegrable f volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact hf
  have hfi : Integrable f (volume.restrict (Ioc 0 t)) := hint.1
  have hle :
      (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (f s)) ≤
        ENNReal.ofReal (H 0) := by
    calc
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, D s := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact he s hs
      _ ≤ ENNReal.ofReal (H t) + (∫⁻ s in Ioc (0 : ℝ) t, D s) :=
        le_add_of_nonneg_left bot_le
      _ ≤ ENNReal.ofReal (H 0) := hbal.interval 0 t le_rfl ht
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (hbal.nonneg 0 le_rfl)] at hreal
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc hd hint,
    intervalIntegral.integral_of_le ht.le,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans hreal

private lemma clock_excess {M g H : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {t A B b : ℝ}
    (ht : 0 < t) (hbal : Balance H D)
    (hc : ContinuousOn M (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt M (g s) s)
    (hB : 0 ≤ B) (hb : 0 < b)
    (he : ∀ s, 0 ≤ s → ∀ d : ℝ, 0 ≤ d → D s ≤ ENNReal.ofReal d →
      g s ≤ A + B * M s + b*d)
    (hmax : ∀ s ∈ Icc (0 : ℝ) t, M s ≤ M t) :
    M t - t * (A + B * M t) - M 0 ≤ H 0 * b := by
  let C := A + B * M t
  let F : ℝ → ℝ := fun s => (M s - s * C) / b
  let f : ℝ → ℝ := fun s => (g s - C) / b
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
  have hF : ContinuousOn F (Icc 0 t) := by
    unfold F
    simp only [div_eq_mul_inv]
    exact ((hc.mono hsub).sub (continuousOn_id.mul continuousOn_const)).mul
      continuousOn_const
  have hf : ContinuousOn f (Icc 0 t) := by
    unfold f
    simp only [div_eq_mul_inv]
    exact ((hg.mono hsub).sub continuousOn_const).mul continuousOn_const
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt F (f s) s := by
    intro s hs
    have h := ((hd s hs.1).sub ((hasDerivAt_id' s).mul_const C)).div_const b
    simp only [Pi.sub_apply, one_mul] at h
    exact h
  have hbound : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal (f s) ≤ D s := by
    intro s hs
    by_cases htop : D s = ⊤
    · rw [htop]
      exact le_top
    · have hcost := he s hs.1.le (D s).toReal ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal htop).symm.le
      have hM := mul_le_mul_of_nonneg_left (hmax s ⟨hs.1.le, hs.2⟩) hB
      have hle : f s ≤ (D s).toReal := by
        change (g s - C) / b ≤ (D s).toReal
        apply (div_le_iff₀ hb).2
        dsimp [C]
        linarith only [hcost, hM]
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal htop)
  have hi := clock_comparison ht hbal hF hf hderiv hbound
  change (M t - t * C) / b - (M 0 - 0 * C) / b ≤ H 0 at hi
  rw [zero_mul, sub_zero, ← sub_div, div_le_iff₀ hb] at hi
  exact hi

theorem soft_clock {M g H : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {T A B b : ℝ}
    (ht : 0 < T) (hbal : Balance H D)
    (hc : ContinuousOn M (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ s, 0 < s → HasDerivAt M (g s) s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b) (htb : B*T ≤ 1/2)
    (he : ∀ s, 0 ≤ s → ∀ d : ℝ, 0 ≤ d → D s ≤ ENNReal.ofReal d →
      g s ≤ A + B * M s + b*d)
    (h0 : 0 ≤ M 0) :
    M T ≤ 2 * M 0 + 2 * (A*T + b*H 0) := by
  have hsub : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ hs => hs.1
  obtain ⟨t, hmem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) (hc.mono hsub)
  have hMT : M T ≤ M t := hmax (right_mem_Icc.mpr ht.le)
  have hMt : 0 ≤ M t := h0.trans (hmax (left_mem_Icc.mpr ht.le))
  have hlocal : ∀ s ∈ Icc (0 : ℝ) t, M s ≤ M t := by
    intro s hs
    exact hmax ⟨hs.1, hs.2.trans hmem.2⟩
  have hlin : M t - t * (A + B * M t) - M 0 ≤ H 0 * b := by
    rcases hmem.1.eq_or_lt with hz | hpos
    · subst t
      simpa using mul_nonneg (hbal.nonneg 0 le_rfl) hb.le
    · exact clock_excess hpos hbal hc hg hd hB hb he hlocal
  have hBt : B * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hmem.2 hB).trans htb
  have habsorb := mul_le_mul_of_nonneg_right hBt hMt
  have hAt := mul_le_mul_of_nonneg_left hmem.2 hA
  linarith only [hMT, hlin, habsorb, hAt]

end Soft

end Landau
