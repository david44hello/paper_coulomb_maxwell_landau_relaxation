-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.AverageDistance
public import Landau.PositiveRows
public import Landau.FiberEntropy
public import Landau.RowRotation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem first_regular (hn : 4 ≤ n) (C : Spectrum) {F : Field n} (hf : positiveSmooth F) :
    RowSmooth [] (rowMeanOne C F) :=
  (smooth_averages (@rowLaw_isometry) _ hn C F hf.1).1

theorem mean_all_rows (hs : RowSupport) (hn : 4 ≤ n)
    (C : Spectrum) {F : Field n} (hf : positiveSmooth F) :
    (∫ u, rowMeanOne C F u ∂rowLaw []) = rowAverage C F := by
  have h := first_regular hn C hf
  have hi := row_of_smooth hs hn .nil h.2.continuousOn
  have hp := positive_rowMeanOne C hf
  have := row_probability ([] : List (Row n))
  have hpos := positive_integral hi hp
  have he : ENNReal.ofReal (∫ u, rowMeanOne C F u ∂rowLaw []) =
      three (fun u v w => ENNReal.ofReal (F (assemble C u v w))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hp x).le)]
    apply lintegral_congr
    intro u
    have ha : Continuous (fun p : Row n × Row n => assemble C u p.1 p.2) :=
      (assembly_diff C).continuous.comp (continuous_const.prodMk continuous_id)
    have hc : Continuous (fun p : Row n × Row n => F (assemble C u p.1 p.2)) :=
      hf.1.continuous.comp ha
    have hr : rowMeanOne C F u =
        ∫ p, F (assemble C u p.1 p.2) ∂jointRows u := (joint_integral u hc).symm
    rw [hr,ofReal_integral_eq_lintegral_ofReal (joint_integrable u hc)
      (Eventually.of_forall fun _ => (hf.2.1 _).le),
      joint_lintegral u hc.measurable.ennreal_ofReal]
  unfold rowAverage
  rw [← he,ENNReal.toReal_ofReal hpos.le]

theorem first_distance (hs : RowSupport) (hn : 4 ≤ n)
    (C : Spectrum) {F : Field n} (hf : positiveSmooth F) :
    ENNReal.ofReal (∫ u, distanceSquare (rowMeanOne C F) u ∂rowLaw []) ≤
      three (fun u v w => ENNReal.ofReal (distanceSquare F (assemble C u v w))) := by
  have h := (first_regular hn C hf).2.continuousOn
  have hdc : ContinuousOn (distanceSquare (rowMeanOne C F)) (rowSphere []) :=
    (h.sqrt.sub continuousOn_const).pow 2
  have hi := row_of_smooth hs hn .nil hdc
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_mono
  intro u
  have := joint_probability u
  let f := fun p : Row n × Row n => F (assemble C u p.1 p.2)
  have ha : Continuous (fun p : Row n × Row n => assemble C u p.1 p.2) :=
    (assembly_diff C).continuous.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous f := hf.1.continuous.comp ha
  have hd : Continuous (distanceSquare f) := (hc.sqrt.sub continuous_const).pow 2
  have hr : (∫ p, f p ∂jointRows u) = rowMeanOne C F u := joint_integral u hc
  have hj := distance_jensen (joint_integrable u hc) (joint_integrable u hd)
    (fun _ => hf.2.1 _) hr (positive_rowMeanOne C hf u)
  have ht := ENNReal.ofReal_le_ofReal hj
  rw [ofReal_integral_eq_lintegral_ofReal (joint_integrable u hd)
    (Eventually.of_forall fun _ => sq_nonneg _), joint_lintegral u hd.measurable.ennreal_ofReal] at ht
  exact ht

end Landau
