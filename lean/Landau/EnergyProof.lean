-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EnergyLsc
public import Landau.SquareFields
public import Landau.EnergyContractionLaw
public import Landau.EnergyScaleLaw
public import Landau.EnergySumLaw
public import Landau.EnergySupLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace EnergyProof

theorem energy {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (theory : MarkovTheory) (hs : Generated Q S) : DirichletEnergy Q := by
  refine ⟨generated_lsc hs,?_,scale theory hs,quadratic theory hs,markov theory hs⟩
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  rw [hs.quadratic (fun _ => 1) (memLp_const _)]
  refine le_antisymm (iSup_le ?_) bot_le
  intro t
  have he : (∫ x, (1 - S t.val (fun _ => 1) x) * 1 ∂πN n) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hs.one _ t.property.le] with x hx
    simp [hx]
  rw [he]
  simp

/-- The limit of the increasing family has all the Dirichlet form
properties. The only use of representation here is to pass from this
single closed form with dense domain to its semigroup. -/
theorem monotone_generation (theory : MarkovTheory)
    (rep : DirichletRepresentation) : MonotoneGeneration := by
  intro n A Q hA smooth sup
  refine rep n Q (supremum ?_ sup) smooth
  intro ε he
  obtain ⟨S,hs⟩ := hA ε he
  exact energy theory hs

end EnergyProof

end Landau
