-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LiftAction
public import Landau.DualPair
public import Landau.JensenMarkov
public import Landau.EtaBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}

theorem conserved_integral (hs : Generated Q S) {u : Field n}
    (hu : Integrable u (πN n)) (hn : (0 : Field n) ≤ᵐ[πN n] u)
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, S t u x ∂πN n) = ∫ x, u x ∂πN n := by
  have := gas_probability n
  have h (b : ℝ) :
      (∫ x, S t u x ∂πN n) * b ≤ (∫ x, u x ∂πN n) * b := by
    have h2 (v : Field n) (hv : MemLp v 2 (πN n)) (_ : (0 : Field n) ≤ᵐ[πN n] v) :
        TestEstimate S v (fun _ => b) 0 0 := by
      intro s hss
      simp only [pairing,integral_mul_const,pairing_mass hs hv hss,actionBound,
        ite_true,zero_mul,add_zero,le_refl]
    have hd := extend_action hs (v := fun _ => b) (memLp_const _) h2 u hu hn t ht
    simpa only [pairing,integral_mul_const,actionBound,ite_true,zero_mul,add_zero] using hd
  exact le_antisymm (by simpa using h 1) (by simpa using h (-1))

theorem propagated_density (hs : Generated Q S) {u : Field n}
    (hd : Density (πN n) u) {t : ℝ} (ht : 0 ≤ t) : Density (πN n) (S t u) := by
  have hi := density_integrable hd
  exact ⟨hs.measurable t ht u hd.meas hi, hs.positive t ht u hi hd.nonneg,
    (conserved_integral hs hi hd.nonneg ht).trans hd.mass⟩

theorem propagated_finite (hs : Generated Q S) {u : Field n}
    (hd : Density (πN n) u) (hf : FiniteH (πN n) u) {t : ℝ} (ht : 0 ≤ t) :
    FiniteH (πN n) (S t u) ∧ h (πN n) (S t u) ≤ h (πN n) u := by
  have := gas_probability n
  have hd' := propagated_density hs hd ht
  obtain ⟨heta,hp,hI⟩ := eta_data hd hf
  have hJ := semigroup_eta hs hd hf ht
  have hb := memLp_one_iff_integrable.mp (hs.contraction 1 le_rfl t ht _
    (memLp_one_iff_integrable.mpr heta)).1
  have he : Integrable (fun x => eta (S t u x)) (πN n) := by
    refine hb.mono' ?_ ?_
    · exact (((hd'.meas.mul (Real.measurable_log.comp hd'.meas)).sub
        hd'.meas).add measurable_const).aestronglyMeasurable
    · filter_upwards [hd'.nonneg,hJ] with x hx hj
      simpa only [Real.norm_eq_abs,abs_of_nonneg (eta_nonnegative hx)] using hj
  have hf' : FiniteH (πN n) (S t u) := by
    have hi := (he.sub (integrable_const (1 : ℝ))).add (density_integrable hd')
    apply hi.congr
    filter_upwards with x
    simp [eta]
  refine ⟨hf',div_le_div_of_nonneg_right ?_ (by unfold Count; positivity)⟩
  rw [← (eta_data hd' hf').2.2,← hI, ← conserved_integral hs heta hp ht]
  exact integral_mono_ae he hb hJ

end Landau
