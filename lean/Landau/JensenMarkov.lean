-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma eta_affine_le (r : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    r * z - exp r + 1 ≤ eta z := by
  unfold eta
  rcases hz.eq_or_lt with hz | hz
  · subst z
    simp only [mul_zero, zero_mul, sub_zero]
    linarith [Real.exp_pos r]
  · have h := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (r - log z)) hz.le
    rw [Real.exp_sub, Real.exp_log hz, div_mul_cancel₀ _ hz.ne'] at h
    nlinarith only [h]

private lemma eta_le_of_rat_affine {z b : ℝ} (hz : 0 ≤ z)
    (hq : ∀ q : ℚ, (q : ℝ) * z - exp (q : ℝ) + 1 ≤ b) :
    eta z ≤ b := by
  have hreal : ∀ r : ℝ, r * z - exp r + 1 ≤ b := by
    intro r
    by_contra! hr
    have hc : Continuous (fun s : ℝ => s * z - exp s + 1) := by
      fun_prop
    have hop : IsOpen {s : ℝ | b < s * z - exp s + 1} :=
      isOpen_lt continuous_const hc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop r hr
    obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn
      (show r < r + ε by linarith)
    have hmem : (q : ℝ) ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hrq)]
      linarith
    exact (not_lt_of_ge (hq q)) (hball hmem)
  rcases hz.eq_or_lt with hz | hz
  · subst z
    have hlim : Tendsto (fun r : ℝ => (1 : ℝ) - exp r)
        atBot (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub Real.tendsto_exp_atBot
    have hb : (1 : ℝ) - 0 ≤ b := by
      apply le_of_tendsto hlim
      filter_upwards with r
      have hr := hreal r
      rw [mul_zero] at hr
      linarith only [hr]
    simpa [eta] using hb
  · simpa only [eta, Real.exp_log hz, mul_comm (log z) z] using hreal (log z)

private lemma generated_affine_le {n : ℕ} {S : Flow n}
    {Q : Field n → ℝ≥0∞} (hs : Generated Q S)
    {u G : Field n} (hu : Integrable u (πN n)) (hG : Integrable G (πN n))
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ)
    (hb : ∀ᵐ x ∂πN n, r * u x - exp r + 1 ≤ G x) :
    ∀ᵐ x ∂πN n, r * S t u x - exp r + 1 ≤ S t G x := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let e : Field n := fun _ => 1
  have he : Integrable e (πN n) := integrable_const (1 : ℝ)
  have hru : Integrable ((-r) • u) (πN n) := hu.const_mul (-r)
  have hce : Integrable ((exp r - 1) • e) (πN n) :=
    he.const_mul (exp r - 1)
  have hp : (0 : Field n) ≤ᵐ[πN n] G + (-r) • u + (exp r - 1) • e := by
    filter_upwards [hb] with x hx
    change 0 ≤ G x + (-r) * u x + (exp r - 1) * 1
    rw [neg_mul, mul_one]
    linarith only [hx]
  have hpos := hs.positive t ht
    (G + (-r) • u + (exp r - 1) • e) ((hG.add hru).add hce) hp
  have ha₁ := hs.add t ht G ((-r) • u) hG hru
  have ha₂ := hs.add t ht (G + (-r) • u) ((exp r - 1) • e)
    (hG.add hru) hce
  have hs₁ := hs.scale t ht (-r) u hu
  have hs₂ := hs.scale t ht (exp r - 1) e he
  have hone : S t e =ᵐ[πN n] e := hs.one t ht
  filter_upwards [hpos, ha₂, ha₁, hs₁, hs₂, hone] with x hx h₂ h₁ hu' he' ho
  change 0 ≤ S t (G + (-r) • u + (exp r - 1) • e) x at hx
  rw [h₂, Pi.add_apply, h₁, Pi.add_apply, hu', he'] at hx
  change 0 ≤ S t G x + (-r) * S t u x + (exp r - 1) * S t e x at hx
  change S t e x = 1 at ho
  rw [ho, neg_mul, mul_one] at hx
  linarith only [hx]

theorem semigroup_eta {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞} (hs : Generated Q S)
    {u : Field n} (hd : Density (πN n) u) (hf : FiniteH (πN n) u)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂πN n, eta (S t u x) ≤ S t (fun y => eta (u y)) x := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hS : Generated Q S := hs
  have hu : Integrable u (πN n) := density_integrable hd
  let G : Field n := fun y => eta (u y)
  have hG : Integrable G (πN n) := by
    have hlog : Integrable (fun y => u y * log (u y)) (πN n) := hf
    exact (hlog.sub hu).add (integrable_const (1 : ℝ))
  have hpos : (0 : Field n) ≤ᵐ[πN n] S t u :=
    hS.positive t ht u hu hd.nonneg
  have hq : ∀ᵐ x ∂πN n, ∀ q : ℚ,
      (q : ℝ) * S t u x - exp (q : ℝ) + 1 ≤ S t G x := by
    rw [ae_all_iff]
    intro q
    apply generated_affine_le hS hu hG ht (q : ℝ)
    filter_upwards [hd.nonneg] with x hx
    exact eta_affine_le (q : ℝ) hx
  filter_upwards [hpos, hq] with x hx hqx
  exact eta_le_of_rat_affine hx hqx

end Landau
