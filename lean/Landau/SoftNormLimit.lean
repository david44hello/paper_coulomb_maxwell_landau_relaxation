-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.WeightedNormLimit
public import Landau.TimeEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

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

private lemma sq_mul_mem {w g : Field n} (hw : Continuous w)
    (hg : MemLp g 2 (πN n)) :
    MemLp (fun x => w x * g x) 2 (πN n) := by
  exact weighted_memLp (shell_bounded hw ∞) hg

private lemma sq_mul_tendsto {w f : Field n} (hw : Continuous w)
    (u : ℕ → Field n)
    (hu : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm
      ((fun x => w x * u k x) - (fun x => w x * f x)) 2 (πN n))
      atTop (𝓝 0) := by
  exact weighted_diff_tendsto (shell_bounded hw ∞) u f hu

private lemma real_sq_tendsto (a : ℕ → Field n) (g : Field n)
    (ha : ∀ j, MemLp (a j) 2 (πN n)) (hg : MemLp g 2 (πN n))
    (ht : Tendsto (fun j => eLpNorm (a j - g) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (a j x)^2 ∂πN n) atTop
      (𝓝 (∫ x, (g x)^2 ∂πN n)) := by
  have h := norm_square_tendsto a g ha hg ht
  simp only [Real.norm_eq_abs, sq_abs] at h
  have heq (b : Field n) (hb : MemLp b 2 (πN n)) :
      (∫ x, (b x)^2 ∂πN n) =
        (∫⁻ x, ENNReal.ofReal ((b x)^2) ∂πN n).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg (b x))
      hb.integrable_sq.aestronglyMeasurable
  have hfin : (∫⁻ x, ENNReal.ofReal ((g x)^2) ∂πN n) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg (g x))]
    exact ENNReal.ofReal_ne_top
  rw [heq g hg]
  refine ((ENNReal.tendsto_toReal hfin).comp h).congr' ?_
  exact Eventually.of_forall fun j => (heq (a j) (ha j)).symm

private lemma weighted_real_sq_tendsto {f : Field n} (u : ℕ → Field n)
    (hs : ∀ j, MemLp (u j) 2 (πN n)) (hf : MemLp f 2 (πN n))
    (hu : Tendsto (fun j => eLpNorm (u j - f) 2 (πN n)) atTop (𝓝 0))
    {w : Field n} (hw : Continuous w) :
    Tendsto (fun j => ∫ x, (w x * u j x)^2 ∂πN n) atTop
      (𝓝 (∫ x, (w x * f x)^2 ∂πN n)) := by
  exact real_sq_tendsto (fun j x => w x * u j x) (fun x => w x * f x)
    (fun j => sq_mul_mem hw (hs j)) (sq_mul_mem hw hf)
    (sq_mul_tendsto hw u hu)

theorem sq_test_convergence {f : Field n} (u : ℕ → Field n) (hs : ∀ k, ContDiff ℝ ∞ (u k))
    (hf : MemLp f 2 (πN n))
    (hu : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0))
    {v : Field n} (hv : Continuous v) :
    Tendsto (fun k => ∫ x, (u k x)^2 * v x ∂πN n) atTop (𝓝 (∫ x, (f x)^2 * v x ∂πN n)) := by
  let a : Field n := fun x => (v x + 1) / 2
  let b : Field n := fun x => (v x - 1) / 2
  have ha : Continuous a := (hv.add continuous_const).div_const 2
  have hb : Continuous b := (hv.sub continuous_const).div_const 2
  have hm : ∀ j, MemLp (u j) 2 (πN n) :=
    fun j => shell_bounded (hs j).continuous 2
  have heq (g : Field n) (hg : MemLp g 2 (πN n)) :
      (∫ x, (g x)^2 * v x ∂πN n) =
        (∫ x, (a x * g x)^2 ∂πN n) - (∫ x, (b x * g x)^2 ∂πN n) := by
    rw [← integral_sub (sq_mul_mem ha hg).integrable_sq
      (sq_mul_mem hb hg).integrable_sq]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [a, b]
    ring
  have h₁ := weighted_real_sq_tendsto u hm hf hu ha
  have h₂ := weighted_real_sq_tendsto u hm hf hu hb
  rw [heq f hf]
  refine (h₁.sub h₂).congr' ?_
  exact Eventually.of_forall fun j => (heq (u j) (hm j)).symm

end Soft

end Landau
