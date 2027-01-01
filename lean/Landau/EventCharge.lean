-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SliceGraph
public import Landau.WindowBounded
public import Landau.ProfileDensity
public import Landau.ProfileMass
public import Landau.ProfileTail
public import Landau.ProfileZero
public import Landau.EntropyFinite
public import Landau.EventBound
public import Landau.WindowTail

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {f : V → ℝ} {g : V → V} {ν : Measure Parameters}

theorem event_unbounded {n : ℕ} {γ C B : ℝ} (hb : 0 < B) (hbase : Unconditional B γ)
    (hn : 4 ≤ n) (hc : 0 < C) (hm : Master γ C)
    {F : Field n} (hf : Density (πN n) F ∧ Symmetric (πN n) F)
    {L r : ℝ} (hL : 48 ≤ L) (hr : 0 < r)
    {A : Set (Gas n)} (hA : MeasurableSet A) (hdis : ∀ x ∈ A, x ∉ bad n L)
    (hs : scarce A r) :
    ENNReal.ofReal r * ENNReal.ofReal (testMass F A) ≤
      ENNReal.ofReal (C*L^(|γ|/2))*production γ F +
      ENNReal.ofReal C * ENNReal.ofReal (tail F (L/7)) + ENNReal.ofReal (3/Count n) := by
  by_cases hp : production γ F = ⊤
  · have : 0 < L := by linarith
    have hpos : 0 < C * L^(|γ|/2) := by positivity
    rw [hp,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne',top_add,top_add]
    exact le_top
  exact event_master hn hc hm ⟨hf.1,hf.2,finite_at_cost hb hbase hn hf.1 hp⟩ hL hr hA hdis hs

theorem event_ae (tr : TensorRule) (ss : SobolevSlices) (hp : PolarProduct n ν)
    (hf : Normalized f) (hw : WeakRoot f g) (hg : Measurable g)
    {γ C B : ℝ} (hγ : -4 ≤ γ) (h0 : γ ≤ 0)
    (hb : 0 < B) (hbase : Unconditional B γ) (hc : 0 < C) (hm : Master γ C)
    (hn : 4 ≤ n) {δ : ℝ} (hd : δ ≤ 1/4)
    {L r : ℝ} (hL : 48 ≤ L) (hr : 0 < r) {A : Set (Gas n)} (hA : MeasurableSet A)
    (hdis : ∀ x ∈ A, x ∉ bad n L) (hs : scarce A r) :
    ∀ᵐ z ∂ν.restrict (tempWindow δ), ENNReal.ofReal r *
      (∫⁻ x in A, ENNReal.ofReal (profile f z x) ∂πN n) ≤
      (ENNReal.ofReal (C*L^(|γ|/2))*4)*jointD n γ f g z +
        (ENNReal.ofReal C*4)*jointT n (L/42) f z +
        ENNReal.ofReal (3/Count n)*ENNReal.ofReal (total n f z) := by
  have hw' : MeasurableSet (tempWindow δ) :=
    (window_meas (n := n) (a := fun _ => 0) measurable_const 0 0 δ).1
  filter_upwards [ae_restrict_mem hw',ae_restrict_of_ae (profile_regular hp hf).1,
    slice_production tr ss hp hf hw hg hγ h0 hd] with z hz hv hprod
  have hnn : ∀ᵐ x ∂πN n, 0 ≤ profile f z x := by
    filter_upwards [hv.2] with x hx
    unfold profile raw
    exact Finset.prod_nonneg fun i _ => hx i
  by_cases hZ : 0 < total n f z
  · have he := event_unbounded hb hbase hn hc hm (profile_density hf hnn hZ) hL hr hA hdis hs
    have ht (x : V) : energyTail (L/7) x ≤ 4 * energyTail (L/42) (z.1 + √z.2 • x) := by
      have h := window_tail (by linarith : 6 ≤ L/7) hz hd x
      rwa [show L/7/6 = L/42 by ring] at h
    exact charge_bound he (hprod hZ) (profile_tail hnn hv.1 hZ ht)
      (profile_mass hnn hv.1 hZ).symm
  rw [profile_zero hnn hv.1 hZ A,mul_zero]
  exact bot_le

end Landau
