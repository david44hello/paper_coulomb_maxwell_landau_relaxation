-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ReducedIntegral
public import Landau.ColMeasure
public import Landau.HardyLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def band (n : ℕ) (δ : ℝ) := {v : Gas n | collinearity v ∈ Icc δ (1/10)}

def contraction (X : Gas n → Gas n) (v : Gas n) (w : Gas n) :=
  ∑ i, inner ℝ (X v i) (w i)

def divergenceTerm (X : Gas n → Gas n) (D g : Field n) : Field n :=
  fun v => D v * g v ^ 2 + 2 * g v * contraction X v (sphereGrad g v)

/-- The vector field step in Lemma 2.4. D denotes the spherical divergence of X. -/
def HardyField : Prop :=
  ∀ δ χ, Cutoff δ χ → ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ (X : Gas n → Gas n) (D : Field n), Continuous X ∧ Continuous D ∧
    (∀ g : Field n, ContDiff ℝ ∞ g → (∫ v, divergenceTerm X D g v ∂πN n) = 0) ∧
    ∀ v ∈ shell n,
      Count n/2 * (χ (collinearity v)/(collinearity v + ε)) -
        24 * (band n δ).indicator (fun _ => (1:ℝ)) v ≤ D v ∧
      ∀ w : Gas n, contraction X v w ^ 2 ≤ 20/9 * Count n *
        (χ (collinearity v)/(collinearity v + ε)) * reducedAt v w

private theorem hardy_point {m a b d E g v : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hd : m/2 * a - 24*b ≤ d) (hv : v^2 ≤ 20/9 * m * a * E) :
    a * g^2 ≤ 36/m * E + 96/m * (b * g^2) + 4/m * (d*g^2 + 2*g*v) := by
  have hsq : (-2*g*v)^2 ≤ (m/4 * a * g^2 + 9*E)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg g),
      show 0 ≤ m*a*g^2*E by positivity, sq_nonneg (m/4 * a * g^2 - 9*E)]
  have h := le_of_sq_le_sq hsq (by positivity)
  field_simp
  nlinarith only [h, mul_le_mul_of_nonneg_right hd (sq_nonneg g)]

theorem hardy_of_field (h : HardyField) : Hardy := by
  intro δ χ hc n hn g hg
  have := gas_probability n
  have hm : 0 < Count n := by unfold Count; positivity
  have hc0 : Continuous χ := hc.2.2.1.continuous
  have hB : MeasurableSet (band n δ) :=
    (measurable_collinearity n) measurableSet_Icc
  have hE := (shell_bounded (reduced_continuous hg) 1).integrable le_rfl
  have hG : Integrable (fun x => g x ^ 2) (πN n) :=
    (shell_bounded (hg.continuous.pow 2) 1).integrable le_rfl
  have hG' := hG.indicator hB
  rw [mass_limit hg.continuous χ hc0 (measurable_collinearity n)
    (fun _ hx => (collinear_bounds hx).1)]
  apply iSup_le
  intro k
  let ε := ((k:ℝ)+1)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨X,D,hX,hD,hint,hb⟩ := h δ χ hc n hn ε he
  have hcont : Continuous (divergenceTerm X D g) := by
    have hgrad := sphereGrad_continuous hg
    have hgc := hg.continuous
    refine (hD.mul (hgc.pow 2)).add ((continuous_const.mul hgc).mul ?_)
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hX).inner ((continuous_apply i).comp hgrad)
  have hI := (shell_bounded hcont 1).integrable le_rfl
  let r : Field n := fun v => 36/Count n * reducedAt v (sphereGrad g v) +
    96/Count n * (band n δ).indicator (fun v => g v ^ 2) v +
    4/Count n * divergenceTerm X D g v
  have hr : Integrable r (πN n) :=
    ((hE.const_mul _).add (hG'.const_mul _)).add (hI.const_mul _)
  have hp : ∀ᵐ v ∂πN n, 0 ≤ χ (collinearity v) / (collinearity v + ε) * g v ^ 2 ∧
      χ (collinearity v) / (collinearity v + ε) * g v ^ 2 ≤ r v := by
    filter_upwards [gas_shell n] with v hv
    have hu := collinear_bounds (x := v) hv
    have ha := div_nonneg (hc.2.2.2.1 _ hu).1.1 (add_nonneg hu.1 he.le)
    have hb' := hb v hv
    have hi : (band n δ).indicator (fun _ => (1:ℝ)) v * g v ^ 2 =
        (band n δ).indicator (fun v => g v ^ 2) v := by
      by_cases hmem : v ∈ band n δ <;> simp [hmem]
    have hz := hardy_point (g := g v) hm ha (reduced_nonneg hv (sphereGrad g v))
      hb'.1 (hb'.2 (sphereGrad g v))
    rw [hi] at hz
    exact ⟨mul_nonneg ha (sq_nonneg _), hz⟩
  have hr0 : 0 ≤ᵐ[πN n] r := by
    filter_upwards [hp] with v hv
    exact hv.1.trans hv.2
  refine le_trans (b := ∫⁻ v, ENNReal.ofReal (r v) ∂πN n) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [gas_shell n, hp] with v hv hpv
    have hpos := add_pos_of_nonneg_of_pos (collinear_bounds hv).1 he
    rw [← ENNReal.ofReal_div_of_pos hpos, ← div_mul_eq_mul_div]
    exact ENNReal.ofReal_le_ofReal hpv.2
  · rw [← ofReal_integral_eq_lintegral_ofReal hr hr0]
    unfold r
    have hsum : Integrable (fun v => 36/Count n * reducedAt v (sphereGrad g v) +
        96/Count n * (band n δ).indicator (fun v => g v ^ 2) v) (πN n) :=
      (hE.const_mul _).add (hG'.const_mul _)
    rw [integral_add hsum (hI.const_mul _),
      integral_add (hE.const_mul _) (hG'.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hint g hg, mul_zero, add_zero,
      integral_indicator hB, reduced_integral hg]
    have hB0 := integral_nonneg (μ := (πN n).restrict (band n δ))
      (fun x => sq_nonneg (g x))
    have hE0 := energy_nonneg g
    have hiB := hG.integrableOn (s := band n δ)
    change ENNReal.ofReal (36 / Count n * realEnergy g +
      96 / Count n * ∫ x in band n δ, g x ^ 2 ∂πN n) ≤ _
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hiB (Eventually.of_forall fun _ => sq_nonneg _)]
    exact le_rfl

end Landau
