-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma continuous_finiteH {g : Field n} (hg : Continuous g) :
    FiniteH (πN n) g := by
  exact memLp_one_iff_integrable.mp
    (shell_bounded (Real.continuous_mul_log.comp hg) 1)

theorem raw_normalized (u : Field n) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, 0 ≤ u x) {m : ℝ} (hm : (∫ y, u y ^ 2 ∂πN n) = m) (h : 0 < m) :
    let w : Field n := fun y => (√m)⁻¹ * u y
    ContDiff ℝ ∞ w ∧ (∀ y, 0 ≤ w y) ∧ Density (πN n) (squareData w) ∧
    FiniteH (πN n) (squareData w) ∧ rawH (squareData u) = m * H (πN n) (squareData w) := by
  intro w
  have hw : ContDiff ℝ ∞ w := by
    change ContDiff ℝ ∞ (fun y => (√m)⁻¹ * u y)
    exact contDiff_const.mul hu
  have hwp : ∀ y, 0 ≤ w y := by
    intro y
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg m)) (hp y)
  have hcu : Continuous (squareData u) := by
    unfold squareData
    exact hu.continuous.pow 2
  have hcw : Continuous (squareData w) := by
    unfold squareData
    exact hw.continuous.pow 2
  have hsq : ∀ y, squareData w y = squareData u y / m := by
    intro y
    change ((√m)⁻¹ * u y) ^ 2 = u y ^ 2 / m
    rw [mul_pow, inv_pow, Real.sq_sqrt h.le, div_eq_mul_inv, mul_comm]
  have hscale : ∀ y, m * squareData w y = squareData u y := by
    intro y
    rw [hsq y, mul_comm, div_mul_cancel₀ _ h.ne']
  have hmass : (∫ y, squareData u y ∂πN n) = m := hm
  have hwmass : (∫ y, squareData w y ∂πN n) = 1 := by
    apply mul_left_cancel₀ h.ne'
    rw [mul_one, ← integral_const_mul]
    simpa only [hscale] using hmass
  have hd : Density (πN n) (squareData w) := by
    refine ⟨hcw.measurable, ?_, hwmass⟩
    exact Filter.Eventually.of_forall (fun y => sq_nonneg (w y))
  refine ⟨hw, hwp, hd, continuous_finiteH hcw, ?_⟩
  have hint : Integrable (squareData u) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hcu 1)
  have hlog : Integrable
      (fun y => squareData u y * log (squareData u y)) (πN n) :=
    continuous_finiteH hcu
  calc
    rawH (squareData u) =
        ∫ y, squareData u y * log (squareData u y) -
          squareData u y * log m ∂πN n := by
      rw [integral_sub hlog (hint.mul_const (log m)), integral_mul_const]
      unfold rawH H
      rw [hmass]
    _ = m * H (πN n) (squareData w) := by
      unfold H
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [← mul_assoc m, hscale y, hsq y, ← mul_sub]
      by_cases hy : squareData u y = 0
      · simp [hy]
      · rw [Real.log_div hy h.ne']

end Peel

end Landau
