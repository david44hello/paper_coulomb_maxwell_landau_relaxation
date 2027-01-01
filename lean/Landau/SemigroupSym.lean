-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization
public import Landau.GasReference
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem propagate_cap {n : ℕ} {γ K : ℝ} {F : Path n} (he : evolves γ F)
    (hd : Density (πN n) (F 0)) (hc : Capped (πN n) (F 0) K)
    {t : ℝ} (ht : 0 ≤ t) : Capped (πN n) (F t) K := by
  letI := gas_probability n
  obtain ⟨S, hS, hF⟩ := he
  change Generated (form γ) S at hS
  let c : ℝ := exp (K * Count n)
  let u : Field n := fun _ => 1
  have hu : Integrable u (πN n) := integrable_const (1 : ℝ)
  have hf : Integrable (F 0) (πN n) := density_integrable hd
  have hcu : Integrable (c • u) (πN n) := hu.const_mul c
  have hn : Integrable ((-1 : ℝ) • F 0) (πN n) := hf.const_mul (-1 : ℝ)
  have hpos : (0 : Field n) ≤ᵐ[πN n] c • u + (-1 : ℝ) • F 0 := by
    unfold Capped at hc
    filter_upwards [hc] with x hx
    change 0 ≤ c * 1 + (-1 : ℝ) * F 0 x
    rw [mul_one, neg_one_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr hx
  have hp := hS.positive t ht (c • u + (-1 : ℝ) • F 0) (hcu.add hn) hpos
  have ha := hS.add t ht (c • u) ((-1 : ℝ) • F 0) hcu hn
  have hb := hS.scale t ht c u hu
  have hm := hS.scale t ht (-1 : ℝ) (F 0) hf
  have ho := hS.one t ht
  rw [hF t ht]
  unfold Capped
  filter_upwards [hp, ha, hb, hm, ho] with x hpx hax hbx hmx hox
  change 0 ≤ S t (c • u + (-1 : ℝ) • F 0) x at hpx
  change S t (c • u + (-1 : ℝ) • F 0) x =
    S t (c • u) x + S t ((-1 : ℝ) • F 0) x at hax
  change S t (c • u) x = c * S t u x at hbx
  change S t ((-1 : ℝ) • F 0) x = (-1 : ℝ) * S t (F 0) x at hmx
  change S t u x = 1 at hox
  rw [hax, hbx, hmx, hox, mul_one, neg_one_mul, ← sub_eq_add_neg] at hpx
  exact sub_nonneg.mp hpx

theorem propagate_mass {n : ℕ} {γ : ℝ} {F : Path n} (he : evolves γ F)
    (hd : Density (πN n) (F 0)) (hm : MemLp (F 0) 2 (πN n))
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, F t x ∂πN n) = 1 := by
  letI := gas_probability n
  obtain ⟨S, hS, hF⟩ := he
  change Generated (form γ) S at hS
  have hu : MemLp (fun _ : Gas n => (1 : ℝ)) 2 (πN n) :=
    memLp_const (1 : ℝ)
  rw [hF t ht]
  calc
    (∫ x, S t (F 0) x ∂πN n) =
        ∫ x, S t (F 0) x * 1 ∂πN n := by simp
    _ = ∫ x, F 0 x * S t (fun _ => 1) x ∂πN n :=
      hS.selfAdjoint t ht (F 0) (fun _ => 1) hm hu
    _ = ∫ x, F 0 x ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hS.one t ht] with x hx
      change S t (fun _ => 1) x = 1 at hx
      change F 0 x * S t (fun _ => 1) x = F 0 x
      rw [hx, mul_one]
    _ = 1 := hd.mass

end Landau
