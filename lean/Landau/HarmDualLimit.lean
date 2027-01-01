-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private lemma shell_integrable {q : Field n} (hq : Continuous q) :
    Integrable q (πN n) := by
  exact memLp_one_iff_integrable.mp (shell_bounded hq 1)

private lemma pair_error_le {ε : ℝ} (hf : Continuous f) (hp : Continuous p)
    (hclose : ∀ x ∈ shell n, |f x - p x| < ε) :
    pair f f - (2 * pair f p - pair p p) ≤ ε ^ 2 := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hff : Integrable (fun x => f x * f x) (πN n) :=
    shell_integrable (hf.mul hf)
  have hfp : Integrable (fun x => f x * p x) (πN n) :=
    shell_integrable (hf.mul hp)
  have hpp : Integrable (fun x => p x * p x) (πN n) :=
    shell_integrable (hp.mul hp)
  have hsum : Integrable (fun x => f x * p x + f x * p x) (πN n) :=
    hfp.add hfp
  have hd : Integrable (fun x => f x * p x + f x * p x - p x * p x) (πN n) :=
    hsum.sub hpp
  calc
    pair f f - (2 * pair f p - pair p p) =
        ∫ x, f x * f x - (f x * p x + f x * p x - p x * p x) ∂πN n := by
      unfold pair
      rw [integral_sub hff hd, integral_sub hsum hpp, integral_add hfp hfp, two_mul]
    _ ≤ ∫ _ : Gas n, ε ^ 2 ∂πN n := by
      refine integral_mono_ae (hff.sub hd) (integrable_const _) ?_
      filter_upwards [gas_shell n] with x hx
      change f x * f x - (f x * p x + f x * p x - p x * p x) ≤ ε ^ 2
      have hdist := hclose x hx
      calc
        _ = |f x - p x| ^ 2 := by rw [sq_abs]; ring
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist.le 2
    _ = ε ^ 2 := by simp [integral_const]

theorem from_polynomials (hf : ContDiff ℝ ∞ f)
    (hap : ∀ ε : ℝ, 0 < ε → ∃ p : Field n, ContDiff ℝ ∞ p ∧
      (∀ x ∈ shell n, |f x - p x| < ε) ∧ rate n 1 * (2 * pair f p - pair p p) ≤ dir f f)
    (hr : 0 < rate n 1) : rate n 1 * pair f f ≤ dir f f := by
  by_contra! hlt
  have hden : 0 < 2 * rate n 1 := by positivity
  have hpos : 0 < (rate n 1 * pair f f - dir f f) / (2 * rate n 1) :=
    div_pos (sub_pos.mpr hlt) hden
  obtain ⟨p, hp, hclose, hdual⟩ := hap _ (Real.sqrt_pos.mpr hpos)
  have herr := pair_error_le hf.continuous hp.continuous hclose
  rw [Real.sq_sqrt hpos.le] at herr
  have hmul := (le_div_iff₀ hden).mp herr
  nlinarith only [hmul, hdual, hlt]

end Harmonics

end Landau
