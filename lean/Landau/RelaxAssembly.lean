-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RelaxNearby
public import Landau.RelaxRecovery
public import Landau.RelaxLsc
public import Landau.RelaxScale
public import Landau.RelaxPara
public import Landau.RelaxEquality
public import Landau.RelaxMarkov
public import Landau.RelaxGrad
public import Landau.RelaxCoreAlgebra
public import Landau.RelaxCoefficients
public import Landau.RelaxFinite
public import Landau.CoreLowerSum
public import Landau.CoreCauchyGap
public import Landau.DirichletEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞} {γ ε : ℝ}

theorem relax_le (q : Field n → ℝ≥0∞) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    relaxedForm q f ≤ q f := by
  let v : ℕ → Field n := fun _ => f
  have h : Tendsto (fun k => eLpNorm (v k - f) 2 (πN n)) atTop (𝓝 0) := by
    simpa only [v,sub_self,eLpNorm_zero] using
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := (atTop : Filter ℕ)))
  unfold relaxedForm
  refine (iInf_le _ ⟨v,fun _ => hf,h⟩).trans ?_
  change liminf (fun _ : ℕ => q f) atTop ≤ q f
  simp

theorem relax_generate (rep : FormRepresentation) (h : PreEnergy q) :
    ∃ S : Flow n, Generated (relaxedForm q) S := by
  have near := nearby q
  have recov := recovery near
  have hs := homogeneous h recov
  refine rep n _ (lower near) ?_ hs
    (parallelogram _ (upper h recov) hs) (smooth_markov h) ?_
  · exact le_bot_iff.mp ((relax_le q contDiff_const).trans_eq h.constants)
  · exact fun _ hf => ne_top_of_le_ne_top (h.finite _ hf) (relax_le q hf)

theorem pre_energy (n : ℕ) (γ : ℝ) (he : 0 < ε) (δ : ℝ) :
    PreEnergy (ellipticCore (n := n) γ ε δ) := by
  refine ⟨fun _ hf => core_finite γ δ he hf, core_unit n γ ε δ,
    core_scale γ ε δ, core_para γ ε δ, ?_⟩
  exact fun _ hf T ht _ hT => core_contraction hf T ht hT

theorem cauchy (h : PreEnergy q) : CostCauchy q := by
  intro f v hf hfin hv
  have near := nearby q
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (k,k)).mono fun _ hk => hk.1
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (k,k)).mono fun _ hk => hk.2
  refine gap (fun p => q (v p.1)) (fun p => q (v p.2)) (fun p => q (v p.1 + v p.2))
    hfin (hv.2.2.comp h₁) (hv.2.2.comp h₂)
    (lower_sum h (lower near) hf hv (homogeneous h (recovery near))) _ ?_
  exact fun p => h.parallelogram _ _ (hv.1 p.1) (hv.1 p.2)

theorem representation (rep : FormRepresentation) : DirichletRepresentation := by
  intro m Q hQ hd
  refine rep m Q hQ.lower hQ.constants hQ.scale hQ.parallelogram ?_ hd
  exact fun f hf T _ => hQ.markov f hf T

end ClosureForm

end Landau
