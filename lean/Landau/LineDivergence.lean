-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FieldTrace
public import Landau.TopBend

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {δ ε : ℝ} {χ : ℝ → ℝ} {x : Gas n}

theorem line_regular (hs : SimpleVariation) (he : 0 < ε) (hc : Cutoff δ χ)
    (hx : x ∈ shell n) :
    (∀ᶠ t in 𝓝 (topSquare x), lineWeight (Count n) ε χ t = 0) ∨
      (ContDiffAt ℝ 2 topSquare x ∧
       ContDiffAt ℝ 1 (lineWeight (Count n) ε χ) (topSquare x)) := by
  rcases le_or_gt (collinearity x) (1/10) with h | h
  · exact Or.inr ⟨((hs n).2 x (patch_simple hx h)).1,
      (weight_deriv (count_pos n) he hc (top_value x).symm ⟨(collinear_bounds hx).1,h⟩).1⟩
  · exact Or.inl (patch_zero hc hx h)

theorem line_divergence (hn : 3 ≤ n) (he : 0 < ε) (hc : Cutoff δ χ)
    (hx : x ∈ shell n) (hu : collinearity x ∈ Icc (0:ℝ) (1/10))
    (A : Principal x)
    (hg : grad topSquare x = (2:ℝ) • axproj (A.e 0) x)
    (hh : ∀ z : Gas n, secondAlong topSquare x z = 2 * (component (A.e 0) z +
      mixed x z (A.e 0) (A.e 1) ^ 2 / (A.L - A.B) +
      mixed x z (A.e 0) (A.e 2) ^ 2 / (A.L - A.C))) :
    Count n/2 * (χ (collinearity x)/(collinearity x+ε)) -
      24 * (band n δ).indicator (fun _ => (1:ℝ)) x ≤
    lineWeight (Count n) ε χ (topSquare x) * roundLap topSquare x A.e +
      deriv (lineWeight (Count n) ε χ) (topSquare x) * energy (sphereGrad topSquare x) := by
  have hm := count_pos n
  have hm' : 5 ≤ Count n := by unfold Count; exact_mod_cast (show 5 ≤ n+2 by omega)
  have hL := A.top.trans (top_eq x)
  obtain ⟨hL',hB,hC⟩ := div_minor hx A hL
  have hband : 0 ≤ (band n δ).indicator (fun _ => (1:ℝ)) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hweight : lineWeight (Count n) ε χ (topSquare x) =
      -(χ (collinearity x)/(collinearity x+ε))/(2*(1-collinearity x)) := by
    simp only [lineWeight,top_value]
  obtain ⟨hgrad,hrad⟩ := top_radial A hg hh
  rw [hweight,top_norm hx A hL (top_tangent hx A hg hL),
    (weight_deriv hm he hc (top_value x).symm hu).2,
    roundLap,scatter_trace_sum hx A hh,hrad,hgrad,top_lap_scalar hm hu hL]
  exact hardy_div_scalar hm' hu hL' hB hC he
    (hc.2.2.2.1 _ (collinear_bounds hx)).1.1 hband (cutoff_slope hc hx)

theorem hardy_field (hs : SimpleVariation) (green : RoundGreen) : HardyField := by
  intro δ χ hc n hn ε he
  obtain ⟨X,D,hX,hD,hg,hformula⟩ := green n topSquare (lineWeight (Count n) ε χ)
    (hs n).1 (fun _ hx => line_regular hs he hc hx)
  refine ⟨X,D,hX,hD,hg,?_⟩
  intro x hx
  obtain ⟨hfield,hdiv⟩ := hformula x hx
  rcases le_or_gt (collinearity x) (1/10) with hu | hu
  · obtain ⟨_,A,hgrad,hh⟩ := (hs n).2 x (patch_simple hx hu)
    have hu' : collinearity x ∈ Icc (0:ℝ) (1/10) := ⟨(collinear_bounds hx).1,hu⟩
    have hL := A.top.trans (top_eq x)
    constructor
    · rw [hdiv A.e A.ortho]
      exact line_divergence hn he hc hx hu' A hgrad hh
    · simp only [lineWeight,top_value] at hfield
      exact field_dual hx A hu' he (hc.2.2.2.1 _ (collinear_bounds hx)).1 hL X hfield hgrad
  · have hz : lineWeight (Count n) ε χ =ᶠ[𝓝 (topSquare x)] fun _ => 0 :=
      patch_zero hc hx hu
    have hd : deriv (lineWeight (Count n) ε χ) (topSquare x) = 0 := by
      rw [hz.deriv_eq]
      simp
    have hχ := hc.2.2.2.2.2 (collinearity x) ⟨hu.le,(collinear_bounds hx).2⟩
    have hb : x ∉ band n δ := fun h => (not_le.mpr hu) h.2
    have hD0 := hdiv _ (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
    rw [hz.eq_of_nhds,hd] at hD0
    rw [hz.eq_of_nhds] at hfield
    simp [hfield,hD0,contraction,hb,hχ]

end Landau
