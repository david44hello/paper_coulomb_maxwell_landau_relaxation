-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem sum_product (p r : Gas n) (hv : ∑ i, dot (w i) x • w i = x)
    (hm : ∑ i, dot (w i) x * dot (w i) x = 3 * Count n)
    (hs : ∑ i, dot (w i) p * dot (w i) r = dot p (center r))
    (sq : ∀ B : Bil n, squareSum w x B = 2 * ((3 * Count n) * diagSum w B - B x x)) :
    (∑ i, ∑ j, dot p (wedge (w i) (w j) x) * dot r (wedge (w i) (w j) x)) =
      2 * ((3 * Count n) * dot p (center r) - dot p x * dot r x) := by
  have hsym (a c : Gas n) : dot a c = dot c a := by
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have hdiag : (∑ i, dot p (w i) * dot r (w i)) = dot p (center r) := by
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro i _
    rw [hsym p (w i), hsym r (w i)]
  rw [← hdiag]
  exact sq ((dual p).smulRight (dual r))

end SphereCalculus

end Landau
