-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ProfileScale
public import Landau.HarmonicProof
public import Landau.EigenProof
public import Landau.CovarianceProof
public import Landau.LineDivergence
public import Landau.ScatterDiff
public import Landau.ScatterTwice
public import Landau.ScatterFamily
public import Landau.ScatterGradient
public import Landau.ScatterValues

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem simple_variation : SimpleVariation := by
  intro n
  have h := Variation.hadamard n scatter (scatter_family n)
  rw [scatter_top] at h
  refine ⟨h.1,?_⟩
  intro x hgap
  rw [← scatter_trace] at hgap
  obtain ⟨hc,e,L,B,C,ho,hL,hs,ht,ha,hb,hd,hortho,hdiag,hfirst,hsecond⟩ := h.2 x hgap
  rw [scatter_trace] at ht
  have hdg (a : V) : component a x = scatter x a a := by
    simp only [component,scatter,pow_two]
  let A : Principal x := {
    e := e, ortho := ho, L := L, B := B, C := C, top := hL, sorted := hs, trace := ht
    val₀ := (hdg _).trans ha
    val₁ := (hdg _).trans hb
    val₂ := (hdg _).trans hd
    orth := hortho
    diag := fun w => by
      rw [← hdiag w]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_two,real_inner_comm (x i) w] }
  refine ⟨hc,A,?_,?_⟩
  · funext i
    ext k
    change fderiv ℝ topSquare x (Pi.single i (EuclideanSpace.single k 1)) =
      ((2:ℝ) • axproj (e 0) x) i k
    rw [hfirst,scatter_diff,mixed_coordinate]
  · intro z
    rw [hsecond,scatter_twice scatter_diff,scatter_diff,scatter_diff]
    change 2 * component (e 0) z + 2 * _ =
      2 * (component (e 0) z + mixed x z (e 0) (e 1) ^ 2 / (L-B) +
        mixed x z (e 0) (e 2) ^ 2 / (L-C))
    ring

/-- Lemma 2.3 on the covariance marginal. -/
theorem covariance_estimates (be : RoundBakryEmery) : BaseEstimates :=
  base_estimates be Harmonics.poincare (projected orbit_representation)

/-- Lemma 2.4 including the singular cutoff limit. -/
theorem collinear_hardy : Hardy :=
  hardy_of_field (hardy_field simple_variation SphereCalculus.round_green)

/-- Both conclusions of Lemma 2.6, the spectral gap and the localized L² estimate. -/
theorem spectral_and_collinear (be : RoundBakryEmery)
    (pcr : RowPoincare) : Gap ∧ Collinear := by
  obtain ⟨χ,hc⟩ := line_cutoff
  have hv := regular_variance pcr supported_rows (smooth_averages (@rowLaw_isometry)) three_spheres
  refine gap_of_regular collinear_hardy hc hv ?_
  intro n hn
  have hn' : 2 ≤ n := by omega
  obtain ⟨P,hP⟩ := projected orbit_representation n hn'
  refine ⟨P,fun f hf => ?_⟩
  have hb := (P.base hn' be Harmonics.poincare hP).2 f hf
  exact hb.1.trans hb.2

/-- Results of Section 2 and Corollary 3.1. The inputs concern round spheres. -/
theorem section_two
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev) :
    BaseEstimates ∧ Hardy ∧ Gap ∧ Collinear ∧ MaxwellLSI Cabs ∧ Seven 39 1860 ∧
      ∀ γ : ℝ, γ ≤ 0 → Unconditional Cabs γ := by
  have hp := projected orbit_representation
  have hf := hardy_field simple_variation SphereCalculus.round_green
  obtain ⟨hb,hh,hg,hc,hm,hd⟩ := maxwell_tower be Harmonics.poincare ber pcr sob hp hf
  exact ⟨hb,hh,hg,hc,hm,seven_proof hp hf (UnitSphere.estimate s7) rows,hd⟩

theorem maxwell_lsi
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev) :
    0 < Cabs ∧ MaxwellLSI Cabs := by
  have hp := projected orbit_representation
  have hf := hardy_field simple_variation SphereCalculus.round_green
  exact ⟨Cabs_pos,(maxwell_tower be Harmonics.poincare ber pcr sob hp hf).2.2.2.2.1⟩

theorem seven_log
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev) : Seven 39 1860 :=
  seven_proof (projected orbit_representation)
    (hardy_field simple_variation SphereCalculus.round_green) (UnitSphere.estimate s7) rows

theorem unconditional_mlsi
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    {γ : ℝ} (hγ : γ ≤ 0) : Unconditional Cabs γ :=
  soft_of_maxwell Cabs_pos (maxwell_lsi be ber pcr sob).2 hγ

end Landau
