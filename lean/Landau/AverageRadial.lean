-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem pairing_radial {n : ℕ} {F : Field n} (hg : Good F)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    pairing F (radial φ) = ∫ x : Gas n, φ (‖x 0‖^2) * F x ∂πN n := by
  let ψ : Idx n → Field n := fun i x => φ (‖x i‖^2)
  let g : Idx n → Field n := fun i x => ψ i x * F x
  have hψ (i : Idx n) : Continuous (ψ i) := by
    unfold ψ
    fun_prop
  have hF : MemLp F 1 (πN n) :=
    memLp_one_iff_integrable.mpr (density_integrable hg.1)
  have hint (i : Idx n) : Integrable (g i) (πN n) := by
    exact (shell_bounded (hψ i) ⊤).integrable_mul hF
  have heq (i : Idx n) :
      (∫ x, g i x ∂πN n) = ∫ x, g 0 x ∂πN n := by
    let e : Equiv.Perm (Idx n) := Equiv.swap i 0
    have hp := gas_permute e
    have hm : AEStronglyMeasurable (g i)
        (Measure.map (fun v : Gas n => v ∘ e) (πN n)) := by
      rw [hp.map_eq]
      exact (hint i).aestronglyMeasurable
    have hmap := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at hmap
    rw [hmap]
    apply integral_congr_ae
    filter_upwards [hg.2.1 e] with x hx
    change φ (‖x (e i)‖^2) * F (x ∘ e) = φ (‖x 0‖^2) * F x
    rw [hx, show e i = 0 from Equiv.swap_apply_left i 0]
  have hn : Count n ≠ 0 := by
    unfold Count
    positivity
  calc
    pairing F (radial φ) =
        ∫ x, (∑ i, g i x) / Count n ∂πN n := by
      unfold pairing
      apply integral_congr_ae
      filter_upwards with x
      change F x * ((∑ i, ψ i x) / Count n) =
        (∑ i, ψ i x * F x) / Count n
      rw [← Finset.sum_mul, mul_comm (F x), div_mul_eq_mul_div]
    _ = (∫ x, ∑ i, g i x ∂πN n) / Count n := by
      simp only [div_eq_mul_inv, integral_mul_const]
    _ = (∑ i, ∫ x, g i x ∂πN n) / Count n := by
      rw [integral_finsetSum]
      exact fun i _ => hint i
    _ = (∑ _i : Idx n, ∫ x, g 0 x ∂πN n) / Count n := by
      apply congrArg (fun r : ℝ => r / Count n)
      exact Finset.sum_congr rfl (fun i _ => heq i)
    _ = ∫ x, g 0 x ∂πN n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show Fintype.card (Idx n) = n + 2 from Fintype.card_fin _]
      exact (div_eq_iff hn).2 (mul_comm _ _)

end Landau
