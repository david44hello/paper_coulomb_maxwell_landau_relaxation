-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Mixing
public import Landau.ThreeInvariant
public import Landau.TripleLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem mixing_swap (R : Mixing n) (C : Spectrum)
    {f : Gas n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, three (fun u v w => f (act U (assemble C u v w))) ∂R.μ) =
      three (fun u v w => avgNN R.kernel f (assemble C u v w)) := by
  haveI ht := triple_probability n
  haveI hμ := R.prob
  haveI ht' : SFinite (tripleLaw n) := inferInstance
  have hμ' : SFinite R.μ := finite_probability R.μ R.prob
  let X : RowTriple n → Gas n := fun p => assemble C p.1 p.2.1 p.2.2
  have hX : Continuous X := (assembly_diff C).continuous
  let G := fun U p => f (act U (X p))
  have hG : Measurable (Function.uncurry G) := by
    have hh : Measurable (fun p : ParticleOp n × RowTriple n => (p.1,X p.2)) :=
      measurable_fst.prodMk (hX.measurable.comp measurable_snd)
    exact hf.comp ((act_smooth n).continuous.measurable.comp hh)
  have hm (U : ParticleOp n) : Measurable (G U) :=
    hG.comp (measurable_prodMk_left (x := U))
  have hr : Measurable (fun p => ∫⁻ U, G U p ∂R.μ) := hG.lintegral_prod_left
  calc
    _ = ∫⁻ U, ∫⁻ p, G U p ∂tripleLaw n ∂R.μ := by
      apply lintegral_congr
      intro U
      exact (triple_integral (hm U)).symm
    _ = ∫⁻ p, ∫⁻ U, G U p ∂R.μ ∂tripleLaw n := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      rw [triple_integral hr]
      apply congrArg three
      funext u v w
      unfold avgNN Mixing.kernel
      exact (lintegral_map hf (act_eval_meas _)).symm

theorem mixing_spectral (R : Mixing n) (hn : 2 ≤ n)
    (htrans : TransitiveLabels n) (hs : SpectralFrames n)
    (hrot : ∀ (C : Spectrum) (f : Gas n → ℝ≥0∞), Measurable f →
      ∀ U : ParticleOp n, labelOrthogonal U →
      three (fun u v w => f (act U (assemble C u v w))) =
        three (fun u v w => f (assemble C u v w))) :
    ∀ᵐ x ∂πN n, ∃ C : Spectrum, C.u = collinearity x ∧
      ∀ f : Gas n → ℝ≥0∞, Measurable f →
        (∫⁻ y, f y ∂R.kernel x) = three (fun u v w => f (assemble C u v w)) := by
  have := R.prob
  filter_upwards [hs] with x hx
  obtain ⟨C,a,b,c,ha,hb,hc,rfl⟩ := hx
  refine ⟨C,(frame_collinearity C (orthogonal_energy C) ha hb hc).symm,?_⟩
  intro f hf
  have hconst (u v w : Row n) (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u])
      (hw : w ∈ rowSphere [u,v]) :
      avgNN R.kernel f (assemble C u v w) = ∫⁻ y, f y ∂R.kernel (assemble C a b c) := by
    have h₁ := assembled_shell C a b c ha.1 hb.1 hc.1 ha.2.1 hb.2.1 hc.2.1
    have h₂ := assembled_shell C u v w hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1
    obtain ⟨U,hU,he⟩ := htrans _ h₁ _ h₂ (frame_covariance C ha hb hc hu hv hw)
    unfold avgNN
    rw [← he,kernel_same R U hU]
  rw [← three_of_frame_constant hn _ _ hconst,← mixing_swap R C hf]
  have he : (fun U => three (fun u v w => f (act U (assemble C u v w)))) =ᵐ[R.μ]
      (fun _ => three (fun u v w => f (assemble C u v w))) :=
    R.support.mono (hrot C f hf)
  rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]

end Landau
