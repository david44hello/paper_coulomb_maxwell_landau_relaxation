-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.IsotropicAverage
public import Landau.IsotropicTransitive
public import Landau.IsotropicCommute
public import Landau.IsotropicVolume
public import Landau.IsotropicSigma
public import Landau.IsotropicRestore
public import Landau.IsotropicKernel
public import Landau.IsotropicProduct

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic

variable {n : ℕ}

private theorem radial_measurable (n : ℕ) :
    Measurable (gasRadial (n := n)) := by
  unfold gasRadial energy center
  apply Measurable.of_eval
  intro i
  fun_prop

private theorem equiv_of_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : E →L[ℝ] E) (h : ∀ z, ‖U z‖ = ‖z‖) :
    ∃ I : E ≃ₗᵢ[ℝ] E, ∀ z, I z = U z := by
  let f : E →ₗᵢ[ℝ] E := { toLinearMap := U.toLinearMap, norm_map' := h }
  have surj : Function.Surjective U.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective]
    exact f.injective
  exact ⟨{ toLinearEquiv := LinearEquiv.ofBijective U.toLinearMap ⟨f.injective,surj⟩,
           norm_map' := h }, fun _ => rfl⟩

theorem shell_move (U : Op n) (hu : Orth U) :
    MeasurePreserving (move U) (πN n) (πN n) := by
  obtain ⟨I,hI⟩ := equiv_of_norm U hu.1
  have hp := gas_gaussian_invariant (move U) I (fun x => hI (WithLp.toLp 2 x))
  have comm : move U ∘ gasRadial = gasRadial ∘ move U :=
    funext fun x => (respects_affine hu 0 1 x).2
  refine ⟨hp.measurable, ?_⟩
  unfold πN
  rw [Measure.map_map hp.measurable (radial_measurable n), comm,
    ← Measure.map_map (radial_measurable n) hp.measurable, hp.map_eq]

/-- Separate empirical mean and temperature from the normalized angular
variable by averaging over the orthogonal maps preserving the sum. -/
theorem polar_coordinates : PolarCoordinates := by
  intro n
  obtain ⟨A⟩ := average_exists n
  refine ⟨(flatVol n).map sampleStats, plane_change A
    (shell_average A transitive shell_move) ?_ (fun _ h => volume_move h) (restore n)
      (stats_sigma n)⟩
  exact fun h u t x => (respects_affine h u t x).1

end Isotropic

end Landau
