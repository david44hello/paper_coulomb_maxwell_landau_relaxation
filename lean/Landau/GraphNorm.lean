-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NormalDensity
public import Landau.FluxMeas
public import Landau.GraphLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem norm_tendsto {n : ℕ} {F : Field n} (hf : Density (πN n) F)
    (u : ℕ → Field n) (hs : ∀ k, ContDiff ℝ ∞ (u k)) (hm : MemLp (fun x => √(F x)) 2 (πN n))
    (hu : Tendsto (fun k => eLpNorm (u k - fun x => √(F x)) 2 (πN n)) atTop (𝓝 0))
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => normalizer (u k) (ε k)) atTop (𝓝 1) := by
  letI := gas_probability n
  have hmem : ∀ k, MemLp (u k) 2 (πN n) :=
    fun k => shell_bounded (hs k).continuous 2
  have hlim := norm_square_tendsto u (fun x => √(F x)) hmem hm hu
  have hmass :
      (∫⁻ x, ENNReal.ofReal (‖√(F x)‖ ^ 2) ∂πN n) = 1 := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (F x) ∂πN n := by
        apply lintegral_congr_ae
        filter_upwards [hf.nonneg] with x hx
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]
      _ = ENNReal.ofReal (∫ x, F x ∂πN n) :=
        (ofReal_integral_eq_lintegral_ofReal (density_integrable hf) hf.nonneg).symm
      _ = 1 := by rw [hf.mass, ENNReal.ofReal_one]
  rw [hmass] at hlim
  have hreal :
      Tendsto
        (fun k => (∫⁻ x, ENNReal.ofReal (‖u k x‖ ^ 2) ∂πN n).toReal)
        atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp hlim
  have heq (k : ℕ) :
      normalizer (u k) (ε k) =
        (∫⁻ x, ENNReal.ofReal (‖u k x‖ ^ 2) ∂πN n).toReal + ε k := by
    have hi : Integrable (fun x => ‖u k x‖ ^ 2) (πN n) := by
      apply MemLp.integrable_norm_pow
      · exact shell_bounded (hs k).continuous _
      · norm_num
    have hn : 0 ≤ᵐ[πN n] (fun x => ‖u k x‖ ^ 2) :=
      Eventually.of_forall fun x => sq_nonneg _
    rw [← integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
    simp only [Real.norm_eq_abs, sq_abs] at hi ⊢
    rw [normalizer, integral_add hi (integrable_const _)]
    simp [integral_const]
  simp_rw [heq]
  simpa only [ENNReal.toReal_one, add_zero] using hreal.add he

theorem cost_tendsto {n : ℕ} {g : Flux n} (u : ℕ → Field n) (hs : ∀ k, ContDiff ℝ ∞ (u k))
    (hm : ∀ i j, MemLp (g i j) 2 (πN n))
    (hu : ∀ i j, Tendsto (fun k => eLpNorm (rotation (u k) i j - g i j) 2 (πN n))
      atTop (𝓝 0)) :
    Tendsto (fun k => cost 0 (rotation (u k))) atTop (𝓝 (cost 0 g)) := by
  simp only [cost, pairWeight, zero_div, ENNReal.rpow_zero, one_mul]
  apply ENNReal.Tendsto.const_mul <;> try (simp; done)
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact norm_square_tendsto (fun k => rotation (u k) i j) (g i j)
    (fun k => shell_bounded (rotation_cont (hs k) i j) 2) (hm i j) (hu i j)

end Landau
