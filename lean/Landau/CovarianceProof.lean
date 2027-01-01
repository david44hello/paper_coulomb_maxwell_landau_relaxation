-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesProof
public import Landau.AxesBorel
public import Landau.AxesExpansion
public import Landau.AxesTrace
public import Landau.AxesScale
public import Landau.AxesNorm
public import Landau.Transitive
public import Landau.MixMarginal
public import Landau.MixSpectral
public import Landau.MixExist
public import Landau.RotTriple
public import Landau.ActGaussian

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Normalize a single scatter matrix and reconstruct the configuration. -/
theorem axes_frame {x : Gas n} (hx : x ∈ shell n) (A : Axes x) : x ∈ regularRows n := by
  have hm := count_pos n
  let C : Spectrum := {
    e := A.e
    ortho := A.ortho
    first := axisVal x (A.e 0)
    second := axisVal x (A.e 1)
    third := axisVal x (A.e 2)
    ordered := ⟨div_lt_div_of_pos_right (A.desc (show (1 : Fin 3) < 2 by decide)) hm,
      div_lt_div_of_pos_right (A.desc (show (0 : Fin 3) < 1 by decide)) hm⟩
    full := div_pos A.full hm
    trace := axes_trace A hx }
  obtain ⟨hu,hv,hw⟩ := axes_rows A hx.2
  exact ⟨C,_,_,_,hu,hv,hw,axes_expansion (x := x) C rfl rfl rfl⟩

theorem spectral_frames (hn : 2 ≤ n) : SpectralFrames n := by
  have hmeas : Measurable (gasRadial (n := n)) := by
    unfold gasRadial energy center
    apply Measurable.of_eval
    intro i
    fun_prop
  have haxis : ∀ᵐ x ∂πN n, Nonempty (Axes x) := by
    rw [πN,ae_map_iff hmeas.aemeasurable (axes_measurable n)]
    filter_upwards [PrincipalAxes.principal_axes n hn] with x hx
    exact axes_radial hx.some
  filter_upwards [gas_shell n,haxis] with x hx ha
  exact axes_frame hx ha.some

/-- Average over the orthogonal group fixing constants. Equality of Gram
matrices identifies orbits. Right invariance makes the average constant on
each orbit. The three successive sphere averages have the same law. -/
theorem orbit_representation : OrbitRepresentation := by
  intro n hn
  obtain ⟨R⟩ := mixing_exists n
  have ht := transitive_labels n
  have hi : ShellInvariance n := fun _ h => act_invariant h
  let P : CovarianceLaw n := {
    K := R.kernel
    prob := kernel_probability R
    integrable := kernel_integrable R
    support := kernel_support R
    marginal := fun _ hf => mixing_marginal R ht hi hf
    stationary := kernel_stationary R hi
    spectral := mixing_spectral R hn ht (spectral_frames hn) invariant_three }
  exact ⟨P,⟨⟨R.μ,R.prob,R.support,fun _ => rfl⟩⟩⟩

end Landau
