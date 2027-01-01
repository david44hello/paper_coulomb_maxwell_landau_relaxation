-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GraphLimit
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma weighted_norm_pointwise {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (w : Ω → ℝ) (u : Ω → E) :
    (∫⁻ x, ENNReal.ofReal (w x ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖w x • u x‖ ^ 2) ∂μ := by
  have hx : ∀ x, ENNReal.ofReal (w x ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2) =
      ENNReal.ofReal (‖w x • u x‖ ^ 2) := by
    intro x
    have hr : ‖w x • u x‖ ^ 2 = w x ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hr, ENNReal.ofReal_mul (sq_nonneg (w x))]
  exact lintegral_congr hx

private lemma weighted_memLp {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {w : Ω → ℝ} {u : Ω → E}
    (hw : MemLp w ∞ μ) (hu : MemLp u 2 μ) :
    MemLp (fun x => w x • u x) 2 μ := by
  have h1 : MemLp (w • u) 2 μ := MemLp.smul (p := ∞) (q := 2) (r := 2) hw hu
  exact h1

private lemma weighted_diff_tendsto {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {w : Ω → ℝ}
    (hw : MemLp w ∞ μ) (f : ℕ → Ω → E) (g : Ω → E)
    (ht : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((fun x => w x • f k x) - (fun x => w x • g x)) 2 μ)
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => eLpNorm w ∞ μ * eLpNorm (f k - g) 2 μ) atTop
      (𝓝 (eLpNorm w ∞ μ * 0)) :=
    ENNReal.Tendsto.const_mul ht (Or.inr hw.eLpNorm_ne_top)
  rw [mul_zero] at h0
  have hle : ∀ k, eLpNorm ((fun x => w x • f k x) - (fun x => w x • g x)) 2 μ ≤
      eLpNorm w ∞ μ * eLpNorm (f k - g) 2 μ := by
    intro k
    have heq : ((fun x => w x • f k x) - (fun x => w x • g x)) = w • (f k - g) := by
      funext x
      exact (smul_sub (w x) (f k x) (g x)).symm
    rw [heq]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hw.aestronglyMeasurable
  have hnn : ∀ k, (0 : ℝ≥0∞) ≤
      eLpNorm ((fun x => w x • f k x) - (fun x => w x • g x)) 2 μ := by
    intro k
    simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hnn hle

private lemma weighted_norm_aux {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {w : Ω → ℝ}
    (hw : MemLp w ∞ μ) (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (w x ^ 2) * ENNReal.ofReal (‖f k x‖ ^ 2) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (w x ^ 2) * ENNReal.ofReal (‖g x‖ ^ 2) ∂μ)) := by
  have hmain : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (‖w x • f k x‖ ^ 2) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (‖w x • g x‖ ^ 2) ∂μ)) :=
    norm_square_tendsto (fun k x => w x • f k x) (fun x => w x • g x)
      (fun k => weighted_memLp hw (hf k)) (weighted_memLp hw hg)
      (weighted_diff_tendsto hw f g ht)
  rw [weighted_norm_pointwise w g]
  exact hmain.congr (fun k => (weighted_norm_pointwise w (f k)).symm)

theorem weighted_norm_square_tendsto {n : ℕ} (w : Field n) (hw : Continuous w)
    (f : ℕ → Gas n → V) (g : Gas n → V) (hf : ∀ k, MemLp (f k) 2 (πN n))
    (hg : MemLp g 2 (πN n)) (ht : Tendsto (fun k => eLpNorm (f k - g) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (w x^2) * ENNReal.ofReal (‖f k x‖^2) ∂πN n)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (w x^2) * ENNReal.ofReal (‖g x‖^2) ∂πN n)) := by
  have hwm : MemLp w ∞ (πN n) := shell_bounded hw ∞
  exact weighted_norm_aux hwm f g hf hg ht

end Landau
