-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Translated

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem cost_pull {n : ℕ} {μ ν : Measure (Gas n)} {A : Gas n → Gas n}
    (hp : MeasurePreserving A μ ν) {f : Field n} {g : Flux n} (hg : graphFor ν f g) :
    zeroCost μ (fun i j => g i j ∘ A) = zeroCost ν g := by
  unfold zeroCost
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  let Φ : V → ℝ≥0∞ := fun v => ENNReal.ofReal (‖v‖ ^ 2)
  have hsq : Continuous (fun v : V => ‖v‖ ^ 2) := by
    fun_prop
  have hΦ : Continuous Φ :=
    ENNReal.continuous_ofReal.comp hsq
  have hm : AEMeasurable (fun x => Φ (g i j x)) ν :=
    hΦ.measurable.comp_aemeasurable
      (hg.2.1 i j).aestronglyMeasurable.aemeasurable
  change (∫⁻ x, Φ (g i j (A x)) ∂μ) = ∫⁻ x, Φ (g i j x) ∂ν
  rw [← hp.map_eq] at hm ⊢
  exact (lintegral_map' hm hp.measurable.aemeasurable).symm

end Landau
