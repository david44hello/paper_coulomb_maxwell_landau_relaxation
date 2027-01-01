-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityLogBound
public import Landau.DualityMassExp
public import Landau.DualityLogMean
public import Landau.DualityContApprox
public import Landau.DualityEnvelope
public import Landau.DualityUniform
public import Landau.DualityTrim
public import Landau.DualityApproxGap
public import Landau.DualityValueBound
public import Landau.DualityRenorm

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

private theorem lip_aux {B : ℝ} {u : V → ℝ} (hB : 0 < B) (hu : Lip B u) :
    LipschitzWith ⟨B,hB.le⟩ u := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,dist_eq_norm]
  exact hu x y

private theorem better_test [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Measurable a) (hk : 0 < K) (hb : Below K a) (hr : r < value μ ν a) :
    ∃ (u : V → ℝ) (D : ℝ), 0 < D ∧ Below D u ∧ Lip D u ∧
      (∫ v, exp (u v) ∂ν) ≤ 1 ∧ r < ∫ v, u v ∂μ := by
  let ε := (value μ ν a - r) / (4 * (1+exp K))
  have he : 0 < ε := div_pos (sub_pos.mpr hr) (by positivity)
  obtain ⟨g,hs,hg,hgμ,hgν⟩ := continuous_approx (μ:=μ) (ν:=ν) hm hk hb he
  have htl : LipschitzWith 1 (trim K) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (trim_data hk x).2.2 y
  have hu := htl.uniformContinuous.comp (compact_uniform hg hs)
  have hbd : Below K (trim K ∘ g) := fun x => (trim_data hk (g x)).1
  obtain ⟨u,L,hl,huL,hub,happ⟩ := lipschitz_approx hk hbd hu he
  have ht (x y : ℝ) (hx : |x| ≤ K) : |x - trim K y| ≤ |x-y| := by
    have h := (trim_data hk x).2.2 y
    rwa [(trim_data hk x).2.1 hx] at h
  have huc := (lip_aux hl huL).continuous
  have h1 := trim_uniform_error hm hb hk hg huc hub ht he hgμ
    (hg.integrable_of_hasCompactSupport hs) happ
  have h2 := trim_uniform_error hm hb hk hg huc hub ht he hgν
    (hg.integrable_of_hasCompactSupport hs) happ
  apply normalize_test hk hub hl huL
  apply lt_of_lt_of_le _ (approx_value hk hm huc.measurable hb hub h1 h2)
  have heq : (1+exp K)*(ε+ε) = (value μ ν a-r)/2 := by
    unfold ε
    field_simp
    <;> ring
  rw [heq]
  linarith

/-- Construct bounded Lipschitz witnesses for relative entropy from
truncated log density ratios and simultaneous approximation in L¹. -/
theorem relative_duality : VariationalKL := by
  intro f hf r hr
  let _ := law_probability hf
  let _ := law_probability nontrivial_gaussian.1
  have hlim : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he := (log_mean hf).sub hlim
  rw [sub_zero] at he
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (he.eventually (lt_mem_nhds hr))).exists
  obtain ⟨hm,hb,hb'⟩ := log_test_data hf n
  have hx := approx_mass hf n hm hb'
  have hv : r < value (lawV f) (lawV maxwellian) (logTest f n) := by
    change r < (∫ v, logTest f n v ∂lawV f) - exp (-(n:ℝ)) at h
    unfold value
    linarith only [h,hx]
  exact better_test hm (by exact_mod_cast hn : 0 < (n:ℝ)) hb hv

end Duality

end Landau
