-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TimeEnergy
public import Landau.VaryingRate

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}

/-- Lower semicontinuity in L² follows directly from the semigroup
characterization of the form as a supremum of continuous energies. -/
theorem generated_lsc (hs : Generated Q S) : lscForm Q := by
  intro f g hf hg h
  rw [hs.quadratic g hg]
  apply iSup_le
  intro t
  have ht := heat_pair_convergence hs t.property.le hf hg h
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (ht.div_const t.val)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  refine Eventually.of_forall fun k => ?_
  rw [hs.quadratic _ (hf k)]
  exact le_iSup (fun s : {r : ℝ // 0 < r} => ENNReal.ofReal
    ((∫ x, (f k x - S s.val (f k) x)*f k x ∂πN n) / s.val)) t

theorem generated_rate_lsc (hs : Generated Q S) {F : ℕ → Field n} {G : Field n}
    (hf : ∀ k, Density (πN n) (F k)) (hg : Density (πN n) G)
    (h : Tendsto (fun k => eLpNorm (F k - G) 1 (πN n)) atTop (𝓝 0)) :
    rate Q G ≤ liminf (fun k => rate Q (F k)) atTop :=
  rate_lsc (generated_lsc hs) hf hg h

end Landau
