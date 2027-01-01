-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem regular_unique {n : ℕ} {f : Field n} {g : Flux n}
    (hg : InGraph f g)
    (hu : ∀ g' : Flux n, InGraph f g' → ∀ i j, g i j =ᵐ[πN n] g' i j)
    (γ ε : ℝ) :
    regularForm γ ε f = ENNReal.ofReal (Count n / 4) * regularCost γ ε g := by
  unfold regularForm
  congr 1
  apply le_antisymm
  · exact iInf_le (fun G : {G : Flux n // InGraph f G} =>
      regularCost γ ε G.val) ⟨g, hg⟩
  · apply le_iInf
    intro G
    apply le_of_eq
    unfold regularCost
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    apply lintegral_congr_ae
    filter_upwards [hu G.val G.property i j] with x hx
    simp only [hx]

theorem form_unique {n : ℕ} {f : Field n} {g : Flux n}
    (hg : InGraph f g)
    (hu : ∀ g' : Flux n, InGraph f g' → ∀ i j, g i j =ᵐ[πN n] g' i j)
    (γ : ℝ) :
    form γ f = ENNReal.ofReal (Count n / 4) * cost γ g := by
  simpa only [regularForm, regularCost, form, cost, pairWeight, add_zero]
    using regular_unique hg hu γ 0

end Landau
