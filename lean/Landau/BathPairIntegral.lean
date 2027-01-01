-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem pair_integral {K : V → V → ℝ} {U : V → ℝ}
    (hm : Measurable (fun z : V × V => K z.1 z.2))
    (hn : ∀ v w, 0 ≤ K v w) (hi : ∀ w, Integrable (fun v => K v w) volume)
    (hU : Integrable U volume) (hu : ∀ w, 0 ≤ U w)
    (hb : ∀ w, (∫ v, K v w) ≤ U w) :
    (∫⁻ z : V × V, ENNReal.ofReal (K z.1 z.2) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (∫ w, U w) := by
  rw [ofReal_integral_eq_lintegral_ofReal hU (ae_of_all _ hu)]
  calc
    _ = ∫⁻ w : V, ∫⁻ v : V, ENNReal.ofReal (K v w) := by
      apply lintegral_prod_symm'
      first
      | exact hm.ennreal_ofReal.aemeasurable
      | exact hm.ennreal_ofReal
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      change (∫⁻ v : V, ENNReal.ofReal (K v w)) ≤ ENNReal.ofReal (U w)
      rw [← ofReal_integral_eq_lintegral_ofReal (hi w)
        (ae_of_all _ fun v => hn v w)]
      exact ENNReal.ofReal_le_ofReal (hb w)

end Bath

end Landau
