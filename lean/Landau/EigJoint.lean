-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem joint (hm : SymmetricFamily M) (e : Frame3)
    (hex : ∀ (x : Gas n) (u v : V),
      M x u v = ∑ i, inner ℝ (e i) u * M x (e i) v) :
    Continuous (fun p : Gas n × V => M p.1 p.2 p.2) := by
  have hcoord (i : Fin 3) :
      Continuous (fun p : Gas n × V => inner ℝ (e i) p.2) := by
    fun_prop
  have hentry (j i : Fin 3) :
      Continuous (fun p : Gas n × V => M p.1 (e j) (e i)) := by
    exact (hm.1 (e j) (e i)).continuous.comp
      (continuous_fst : Continuous (fun p : Gas n × V => p.1))
  have heq :
      (fun p : Gas n × V => M p.1 p.2 p.2) =
      (fun p : Gas n × V =>
        ∑ i, inner ℝ (e i) p.2 *
          (∑ j, inner ℝ (e j) p.2 * M p.1 (e j) (e i))) := by
    funext p
    rw [hex p.1 p.2 p.2]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hm.2.1 p.1 (e i) p.2, hex p.1 p.2 (e i)]
  rw [heq]
  apply continuous_finsetSum
  intro i _
  refine (hcoord i).mul ?_
  apply continuous_finsetSum
  intro j _
  exact (hcoord j).mul (hentry j i)

end Variation

end Landau
