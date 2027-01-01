-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GapMass
public import Landau.GapIntegrate
public import Landau.AverageComparison

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

/-- Fiber inequality away from the collinear set, before integration.
Any choice of center suffices to bound the conditional variance. -/
def RegularVariance : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ C : Spectrum, 1/100 ≤ C.u →
    ∀ f : Field n, ContDiff ℝ ∞ f → ∃ b : ℝ,
      three (fun u v w => ENNReal.ofReal ((f (assemble C u v w) - b)^2)) ≤
        ENNReal.ofReal 457 * fiberEnergy C f

/-- Pointwise inequality before averaging over the covariance. -/
theorem regular_variance_transfer (h : RegularVariance)
    (P : CovarianceLaw n) (hn : 4 ≤ n) {f : Field n} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    let f₂ := fun y => ENNReal.ofReal ((f y - a)^2)
    ∀ᵐ x ∂πN n, avgNN P.K f₂ x ≤ ENNReal.ofReal ((avg P.K f x - a)^2) +
      ENNReal.ofReal 457 * avgNN P.K (fun y => ENNReal.ofReal (reducedAt y (sphereGrad f y))) x +
      ENNReal.ofReal 1 * avgNN P.K ((nearLine n).indicator f₂) x := by
  intro f₂
  filter_upwards [P.spectral, P.support] with x hx hs
  rw [ENNReal.ofReal_one, one_mul]
  by_cases hnear : x ∈ nearLine n
  · have he : avgNN P.K f₂ x = avgNN P.K ((nearLine n).indicator f₂) x := by
      apply lintegral_congr_ae
      filter_upwards [hs] with y hy
      have hy' : y ∈ nearLine n := by
        change collinearity y < 1/100
        rw [hy.2]
        exact hnear
      rw [indicator_of_mem hy']
    exact he.le.trans (le_add_self)
  obtain ⟨C,hC,hthree⟩ := hx
  obtain ⟨b,hb⟩ := h n hn C (by rw [hC]; exact le_of_not_gt hnear) f hf
  have hvar : ENNReal.ofReal (variance (P.K x) f) ≤
      ENNReal.ofReal 457 * avgNN P.K (fun y => ENNReal.ofReal (reducedAt y (sphereGrad f y))) x := by
    have hsq : Measurable (fun y => ENNReal.ofReal ((f y - b)^2)) :=
      ((hf.continuous.sub continuous_const).pow 2).measurable.ennreal_ofReal
    have h1 := P.square_mean x b hf.continuous
    unfold avgNN at h1 ⊢
    rw [hthree _ hsq] at h1
    rw [hthree _ (reduced_continuous hf).measurable.ennreal_ofReal]
    exact (le_self_add.trans h1.ge).trans hb
  unfold f₂
  rw [P.square_mean x a hf.continuous, add_comm (ENNReal.ofReal (variance _ _))]
  exact (add_le_add le_rfl hvar).trans le_self_add

private theorem absorb_total {m V E : ℝ} (hm : 6 ≤ m) (hv : 0 ≤ V) (he : 0 ≤ E)
    (h : ENNReal.ofReal V ≤ 3 * ENNReal.ofReal E +
      ENNReal.ofReal 457 * ENNReal.ofReal E +
      ENNReal.ofReal ((36 * E + 96 * V) / (100 * m))) :
    ENNReal.ofReal V ≤ 576 * ENNReal.ofReal E := by
  have hp : 0 < m := by linarith
  rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 457),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hj : (36 * E + 96 * V) / (100 * m) ≤ (36 * E + 96 * V) / 600 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  rw [show (576:ℝ≥0∞) = ENNReal.ofReal 576 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 576)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem gap_of_regular (hh : Hardy) {χ : ℝ → ℝ} (hc : Cutoff (1/100) χ)
    (h : RegularVariance)
    (hbase : ∀ n : ℕ, 4 ≤ n → ∃ P : CovarianceLaw n, ∀ f : Field n, ContDiff ℝ ∞ f →
      ENNReal.ofReal (variance (πN n) (avg P.K f)) ≤ 3 * reduced f) :
    Gap ∧ Collinear := by
  suffices hg : Gap from ⟨hg,bad_l2_of_gap hg hh hc fun _ _ hx => (collinear_bounds hx).1⟩
  intro n hn f hf
  obtain ⟨P,hP⟩ := hbase n hn
  let a := ∫ x, f x ∂πN n
  let f₂ := fun y => ENNReal.ofReal ((f y - a)^2)
  have hme : Measurable f₂ :=
    ((hf.continuous.sub continuous_const).pow 2).measurable.ennreal_ofReal
  have hq := (P.marginal f hf).1.continuous
  have hbound := P.compare f₂ (fun x => ENNReal.ofReal ((avg P.K f x - a)^2))
    (fun y => ENNReal.ofReal (reducedAt y (sphereGrad f y))) ((nearLine n).indicator f₂)
    hme (((hq.sub continuous_const).pow 2).measurable.ennreal_ofReal)
    (reduced_continuous hf).measurable.ennreal_ofReal (hme.indicator (nearLine_meas n))
    457 1 (regular_variance_transfer h P hn hf a)
  have hbase' := hP f hf
  rw [variance_integral hq, P.mean hf] at hbase'
  rw [lintegral_indicator (nearLine_meas n), ENNReal.ofReal_one, one_mul] at hbound
  rw [reduced_integral hf]
  apply absorb_total (m := Count n) (V := variance (πN n) f)
    (by unfold Count; exact_mod_cast (by omega : 6 ≤ n + 2))
    (integral_nonneg fun _ => sq_nonneg _) (energy_nonneg f)
  conv_lhs => rw [variance_integral hf.continuous]
  rw [← reduced_integral hf]
  exact hbound.trans (add_le_add (add_le_add hbase' le_rfl) (near_variance hh hc hn hf))

end Landau
