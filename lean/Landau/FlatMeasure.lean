-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

theorem flat_gaussian (n : ℕ) :
    (Measure.pi (fun _ : Idx n => stdGaussian V)).map (WithLp.toLp 2) =
      stdGaussian (Flat n) := by
  apply Measure.ext_of_charFun (E := Flat n)
  funext t
  simp only [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum,
    ← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

theorem gas_gaussian_invariant {n : ℕ} (T : Gas n → Gas n)
    (I : Flat n ≃ₗᵢ[ℝ] Flat n)
    (hI : ∀ x, I (WithLp.toLp 2 x) = WithLp.toLp 2 (T x)) :
    MeasurePreserving T (Measure.pi (fun _ : Idx n => stdGaussian V))
      (Measure.pi (fun _ : Idx n => stdGaussian V)) := by
  let e : Flat n ≃L[ℝ] Gas n :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx n => V)
  have hT : T = e ∘ I ∘ e.symm := by
    funext x
    change T x = e (I (WithLp.toLp 2 x))
    rw [hI]
    rfl
  have hg : (Measure.pi (fun _ : Idx n => stdGaussian V)).map e.symm =
      stdGaussian (Flat n) := flat_gaussian n
  have he : (e ∘ e.symm : Gas n → Gas n) = id := by
    funext x
    exact e.apply_symm_apply x
  rw [hT]
  refine ⟨e.continuous.measurable.comp
    (I.continuous.measurable.comp e.symm.continuous.measurable), ?_⟩
  rw [← Measure.map_map e.continuous.measurable
        (I.continuous.measurable.comp e.symm.continuous.measurable),
      ← Measure.map_map I.continuous.measurable e.symm.continuous.measurable,
      hg, stdGaussian_map I, ← hg,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      he, Measure.map_id]

end Landau
