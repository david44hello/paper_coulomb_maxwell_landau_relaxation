-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EventCharge
public import Landau.TensorCost
public import Landau.EventLimit
public import Landau.JointBorel
public import Landau.JointTail
public import Landau.CostReal
public import Landau.ChargeIntegrate
public import Landau.WeakBorel
public import Landau.ProductDensity
public import Landau.WindowTest
public import Landau.WindowInverse
public import Landau.NLStatic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {f : V → ℝ} {g : V → V} {γ C B : ℝ}

theorem sample_charge (tr : TensorRule) (ss : SobolevSlices) (pol : PolarCoordinates)
    (hf : Normalized f) (hw : WeakRoot f g) (hg : Measurable g)
    (hγ : -4 ≤ γ) (h0 : γ ≤ 0)
    (hb : 0 < B) (hbase : Unconditional B γ) (hc : 0 < C) (hm : Master γ C)
    (hn : 4 ≤ n) {δ : ℝ} (hd : δ ≤ 1/4)
    {L r : ℝ} (hL : 48 ≤ L) (hr : 0 < r) {A : Set (Gas n)} (hA : MeasurableSet A)
    (hdis : ∀ x ∈ A, x ∉ bad n L) (hs : scarce A r) :
    ENNReal.ofReal r * (sampleLaw n f) (eventAt n δ A) ≤
      (ENNReal.ofReal (C*L^(|γ|/2))*4)*nlCost γ f g +
        (ENNReal.ofReal C*4)*ENNReal.ofReal (nlTail f (L/42)) + ENNReal.ofReal (3/Count n) := by
  obtain ⟨ν,hp⟩ := pol n
  have h := event_ae tr ss hp hf hw hg hγ h0 hb hbase hc hm hn hd hL hr hA hdis hs
  obtain ⟨hmD,hmT,hmM⟩ := joint_borel (n := n) γ (L/42) hf.density.meas
    (cost_borel γ hf.density.meas hg)
  have hi := integrate_charge ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hmD hmT hmM.ennreal_ofReal h (profile_regular hp hf).2
  rw [joint_cost hp γ hf hg,joint_tail hp hf _ (raw_product hf)] at hi
  rw [window_radial_prob hp hf hA δ (raw_product hf) (fun _ hz _ hx => radial_affine hz hx)]
  exact hi

theorem tail_positive {f : V → ℝ} (hf : Normalized f) (x : ℝ) : 0 ≤ nlTail f x := by
  rw [← (energy_tail_mean hf x).2]
  apply integral_nonneg
  intro v
  unfold energyTail
  split <;> positivity

/-- A single rare event controls the entropy retained after removing the
bad-event contribution. Integrate the raw product before normalizing the
collision cost. No entropy of a marginal density of statistics is needed. -/
theorem nonlinear_transfer (kl : VariationalKL) (ll : SampleLLN) (nc : NormalCoordinates)
    (tr : TensorRule) (ss : SobolevSlices) (pol : PolarCoordinates)
    (hγ : -4 ≤ γ) (h0 : γ ≤ 0)
    (hb : 0 < B) (hbase : Unconditional B γ) (hc : 0 < C) (hm : Master γ C) :
    nlLinear γ (4*C) := by
  intro f hf d hd hD L hL ht
  have hL0 : 0 < L := by linarith
  have ht0 := tail_positive hf (L/42)
  have hcoef : 0 < C * L^(|γ|/2) := by positivity
  have hlim : Tendsto (fun y : ℝ => 4*C*L^(|γ|/2)*y + 4*C*nlTail f (L/42))
      (𝓝[>] d) (𝓝 (4*C*L^(|γ|/2)*d + 4*C*nlTail f (L/42))) :=
    (continuous_const.mul continuous_id |>.add continuous_const).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  change d < y at hy
  have hy' := hd.trans_lt hy
  have hD' : nlD γ f < ENNReal.ofReal y :=
    hD.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hy').mpr hy)
  unfold nlD at hD'
  obtain ⟨p,hp⟩ := iInf_lt_iff.mp hD'
  obtain ⟨g,hgm,hg,hcost⟩ := weak_borel p.property γ
  have hcy : nlCost γ f g ≤ ENNReal.ofReal y := hcost.le.trans hp.le
  apply event_limit kl ll nc hf (by positivity) hL ht
  intro n hn δ hδ A hA hdis r hr hs
  have hh := sample_charge tr ss pol hf hg hgm hγ h0 hb hbase hc hm hn hδ.2 hL hr hA hdis hs
  have hu : 0 ≤ 3/Count n := by unfold Count; positivity
  have hh' := cost_real_bound (p := (sampleLaw n f) (eventAt n δ A))
    hr hcoef.le hc.le hy'.le ht0 hu
    (hh.trans (add_le_add (add_le_add (mul_le_mul_right hcy _) le_rfl) le_rfl))
  rw [← mul_assoc (4:ℝ) C] at hh'
  exact hh'

theorem nonlinear_from_master (kl : VariationalKL) (ll : SampleLLN) (nc : NormalCoordinates)
    (tr : TensorRule) (ss : SobolevSlices) (pol : PolarCoordinates)
    (hγ : -4 ≤ γ) (h0 : γ ≤ 0)
    (hb : 0 < B) (hbase : Unconditional B γ) (hc : 1 ≤ C) (hm : Master γ C) :
    StaticNL γ :=
  nonlinear_optimized (by linarith : 1 ≤ 4*C)
    (nonlinear_transfer kl ll nc tr ss pol hγ h0 hb hbase (by linarith) hm)

end Landau
