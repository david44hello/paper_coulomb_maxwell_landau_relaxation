-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftLocal
public import Landau.SoftIntegral
public import Landau.SoftCloseSet
public import Landau.SoftBoundaryPrep
public import Landau.SoftPairRate
public import Landau.SoftRateFinite
public import Landau.SoftBoundaryPoint
public import Landau.SoftMacro
public import Landau.SoftAggregate
public import Landau.SoftDriftContinuous

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {A B b : ℝ} {u : Field n}

theorem boundary_zero (σ Λ : ℝ) (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ 2 φ)
    (γ : ℝ) (he : 0 < ε) (i j : Idx n) :
    Integrable (boundary γ ε σ Λ φ u i j) (πN n) ∧
    (∫ x, boundary γ ε σ Λ φ u i j x ∂πN n) = 0 := by
  have hm := measurable_close σ Λ i j
  have hi := tested_smooth hu hφ γ he i j
  unfold boundary
  refine ⟨(integrable_finsetSum _ (fun a _ => (hi a).2)).indicator hm,?_⟩
  rw [integral_indicator hm,integral_finsetSum _ (fun a _ => (hi a).2.restrict)]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_const_mul,invariant_derivative i j a hm (close_preserved σ Λ i j a)
    (hi a).1,mul_zero]

theorem angular_rate_le (hu : ContDiff ℝ ∞ u) (γ : ℝ) (he : 0 < ε) (hb : 0 < b) :
    b / (2 * Count n * (Count n - 1)) * (∫ x, fullAngular γ ε u x ∂πN n) ≤
      b * (regularCost γ ε (rotation u)).toReal := by
  have hN := count_pos n
  have hn : 0 < Count n - 1 := by
    apply sub_pos.mpr
    unfold Count
    exact_mod_cast (show 1 < n + 2 by omega)
  obtain ⟨hr,hr'⟩ := smooth_rate_real hu γ he
  rw [(full_angular_integral hu γ he).2,hr',ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) hr), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hr
  field_simp
  <;> nlinarith

theorem graph_from_pair (hb : 0 < b) (h : pairLaw γ k σ Λ A B b) :
    graphEstimate γ k A B b := by
  intro n hn φ hφ ε he u hu
  have hN := count_pos n
  have hN' : 0 < Count n - 1 := sub_pos.mpr (by unfold Count; norm_cast; omega)
  have hz := boundary_zero σ Λ hu hφ.1 γ he.1
  obtain ⟨hint,hzero⟩ := aggregate_bound (by positivity : 0 ≤ 1 / (2 * Count n * (Count n-1)))
    (fun i j => (hz i j).1) (fun i j => (hz i j).2)
  have h0 : Integrable (fun x => u x ^ 2 * drift γ ε φ x) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded ((hu.continuous.pow 2).mul (drift_continuous γ he.1 hφ.1)) 1)
  have h1 : Integrable (fun x => u x ^ 2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hu.continuous.pow 2) 1)
  have h2 : Integrable (fun x => u x ^ 2 * radial φ x) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded ((hu.continuous.pow 2).mul (radial_smooth hφ.1).continuous) 1)
  have h3 := (full_angular_integral hu γ he.1).1.const_mul (b/(2*Count n*(Count n-1)))
  have h12 := (h1.const_mul A).add (h2.const_mul B)
  have hcmp := integral_mono_ae h0 ((h12.add h3).add hint) (by
    filter_upwards [gas_shell n] with x hx
    exact sum_comparison hx hb hφ (h φ hφ ε he n hn x hx)
      (fun i j => point_bound hb he.1 σ Λ x i j (pair_boundary hu hφ.1 γ he.1 x i j)))
  rw [integral_add' (h12.add h3) hint,integral_add' h12 h3,
    integral_add' (h1.const_mul A) (h2.const_mul B),integral_const_mul,
    integral_const_mul,integral_const_mul,hzero,add_zero] at hcmp
  exact hcmp.trans (add_le_add le_rfl (angular_rate_le hu γ he.1 hb))

end Soft

end Landau
