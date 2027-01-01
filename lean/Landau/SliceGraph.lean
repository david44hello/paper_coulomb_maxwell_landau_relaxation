-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ProfileRegular
public import Landau.FluxLocal
public import Landau.FluxPair
public import Landau.FluxAE
public import Landau.FluxIdentity
public import Landau.CollisionFields
public import Landau.FluxWeight
public import Landau.FluxLift
public import Landau.FluxBorel
public import Landau.FluxMeasPair
public import Landau.WindowBorel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {f : V → ℝ} {g : V → V} {ν : Measure Parameters}

theorem slice_graph (tr : TensorRule) (ss : SobolevSlices) (hp : PolarProduct n ν)
    (hf : Normalized f) (hw : WeakRoot f g) :
    ∀ᵐ z ∂ν, 0 < total n f z →
      InGraph (fun x => √(unitSlice n f z x)) (lifted f g z) := by
  have h := ss n ν hp _ _ (tr f g hw n) pairDirection direction_smooth
    (fun i j k x _ => direction_tangent i j k x)
  filter_upwards [h,(profile_regular hp hf).1] with z hz hv
  intro hm
  have hgr := hz ((√(total n f z))⁻¹)
  rw [collision_graph,lifted_eq f g z flux_pairing] at hgr
  exact graph_ae (flux_local hm hv.2).symm hgr

theorem slice_production (tr : TensorRule) (ss : SobolevSlices) (hp : PolarProduct n ν)
    (hf : Normalized f) (hw : WeakRoot f g) (hg : Measurable g)
    {γ : ℝ} (hγ : -4 ≤ γ) (h0 : γ ≤ 0) {δ : ℝ} (hd : δ ≤ 1/4) :
    ∀ᵐ z ∂ν.restrict (tempWindow δ), 0 < total n f z →
      ENNReal.ofReal (total n f z) * production γ (unitSlice n f z) ≤ 4 * jointD n γ f g z := by
  have hmeas : MeasurableSet (tempWindow δ) :=
    (window_meas (n := n) (a := fun _ => 0) measurable_const 0 0 δ).1
  filter_upwards [ae_restrict_mem hmeas,ae_restrict_of_ae (slice_graph tr ss hp hf hw)]
    with z hz hgraph
  intro hm
  have ht : z.2 ∈ Icc (3/4:ℝ) (5/4) := by
    obtain ⟨h1,h2⟩ := abs_le.mp hz.2
    constructor <;> linarith
  refine le_trans ?_ (flux_lift (g := g) hm (flux_weight hγ h0 ht)
    (cost_borel γ hf.density.meas hg) (transport_borel hf.density.meas hg))
  exact mul_le_mul_right
    (iInf_le (fun h : {G : Flux n // InGraph (fun x => √(unitSlice n f z x)) G} =>
      cost γ h.val) ⟨_,hgraph hm⟩) _

end Landau
