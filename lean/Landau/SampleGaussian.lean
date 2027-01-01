-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleWeightedMap
public import Landau.SampleProductIdentify
public import Landau.SamplePolarDensity
public import Landau.WindowInverse
public import Landau.ProductDensity
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

/-- Polar integration already implies independence of the residual
direction for a product of centered standard Gaussians. -/
theorem gaussian_coordinates (pol : PolarCoordinates) : NormalCoordinates := by
  intro n
  obtain ⟨ν,hν,hpos,hmap⟩ := pol n
  let _ := hν
  let _ := gas_probability n
  let p : Parameters × Gas n → Gas n := fun z => affineTest z.1 z.2
  let q : Gas n → Parameters × Gas n := fun x => (sampleStats x,gasRadial x)
  have hr : Measurable (gasRadial (n := n)) := by
    unfold gasRadial energy center
    apply Measurable.of_eval
    intro i
    fun_prop
  have hq : Measurable q := (stats_measurable n).prodMk hr
  obtain ⟨ρ,hρ,he⟩ := polar_density n
  have hp : ∀ᵐ z ∂ν.prod (πN n), 0 < z.1.2 := Measure.quasiMeasurePreserving_fst.ae hpos
  have hs : ∀ᵐ z ∂ν.prod (πN n), z.2 ∈ shell n :=
    Measure.quasiMeasurePreserving_snd.ae (gas_shell n)
  have hinv : ∀ᵐ z ∂ν.prod (πN n), q (p z) = z := by
    filter_upwards [hp,hs] with z hz hx
    exact Prod.ext (stats_affine hx z.1.1 hz) (radial_affine hz hx)
  have hm : Measurable (fun x : Gas n => ENNReal.ofReal (raw maxwellian x)) := by
    unfold raw maxwellian
    fun_prop
  refine ⟨hq,recover_product (ν := ν) ρ hρ ?_⟩
  rw [raw_product nontrivial_gaussian.1,weighted_inverse hmap hq hinv hm]
  apply withDensity_congr_ae
  filter_upwards [hp,hs] with z hz hx
  exact he _ hz _ hx

end Sample

end Landau
