-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TraceGeometry
public import Landau.TraceCover
public import Landau.TraceRestriction
public import Landau.TraceIndicator
public import Landau.TraceJet
public import Landau.TraceRapid

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace TraceL2

variable {n : ℕ} {ν : Measure Parameters} {u : Field n} {G : Gas n → Gas n}

private theorem one_ball (approx : SmoothApprox) (hp : PolarProduct n ν)
    (hu : WeakGas u G) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂ν, (∀ x ∈ shell n, affineTest z x ∈ Metric.ball (0 : Gas n) R) →
      LocalTrace u G z := by
  letI : SigmaFinite ν := hp.1
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  choose v hv he using fun k : ℕ =>
    approx n u G hu R ((1/2:ℝ)^k) hR (by positivity)
  let A : Gas n → Jet n := fun x => (u x, G x)
  let B := Metric.ball (0 : Gas n) R
  let E (k : ℕ) : Gas n → Jet n := jetAt (v k) - A
  let f (k : ℕ) (p : Parameters × Gas n) := B.indicator (E k) (affineTest p.1 p.2)
  have ha : MemLp A 2 ((flatVol n).restrict B) := jet_mem hu R
  have herr (k : ℕ) := indicator_error hp (R := R) (A := E k)
    ((smooth_jet_mem (hv k) R).sub ha)
  have hs := rapid (ν := ν) (μ := πN n) f (fun k => (herr k).1)
    (fun k => (herr k).2.trans_le (he k))
  filter_upwards [hs, restriction hp ha] with z hz hA
  intro hB
  refine ⟨hA hB, v, hv, hz.congr' ?_⟩
  refine Eventually.of_forall fun k => ?_
  have eq : (fun x => f k (z,x)) =ᵐ[πN n] fun x => E k (affineTest z x) := by
    filter_upwards [gas_shell n] with x hx
    exact Set.indicator_of_mem (hB x hx) (E k)
  exact eLpNorm_congr_ae eq

theorem sobolev_slices (approx : SmoothApprox) : SobolevSlices := by
  intro n ν hp u G hu Y hY _
  have hs := ae_all_iff.mpr (fun k : ℕ => one_ball approx hp hu (R := (k:ℝ)+1) (by positivity))
  filter_upwards [hs] with z hz
  obtain ⟨k,hk⟩ := shell_cover (n := n) z
  exact close_trace (hz k hk) Y hY

end TraceL2

end Landau
