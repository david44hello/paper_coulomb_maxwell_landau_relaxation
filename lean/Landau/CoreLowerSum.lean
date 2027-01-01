-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma lower_of_diagonal_sequences (c : ℕ × ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ p : ℕ → ℕ × ℕ, (∀ k, (k, k) ≤ p k) →
      a ≤ liminf (fun k => c (p k)) atTop) :
    a ≤ liminf c atTop := by
  by_contra! hlt
  obtain ⟨r, hcr, hra⟩ := exists_between hlt
  have hex : ∀ k : ℕ, ∃ z : ℕ × ℕ, (k, k) ≤ z ∧ c z ≤ r := by
    intro k
    by_contra hbad
    apply hcr.not_ge
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (k, k)] with z hz
    exact (lt_of_not_ge (fun hle => hbad ⟨z, hz, hle⟩)).le
  choose p hp hcost using hex
  have hle : (fun k => c (p k)) ≤ᶠ[atTop] (fun _ : ℕ => r) :=
    Eventually.of_forall hcost
  apply hra.not_ge
  calc
    a ≤ liminf (fun k => c (p k)) atTop := h p hp
    _ ≤ liminf (fun _ : ℕ => r) atTop :=
      liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)
    _ = r := by simp

private lemma recovery_sum_tendsto
    {f : Field n} (hf : MemLp f 2 (πN n)) {u : ℕ → Field n}
    (hu : Recovers q f u) (p : ℕ → ℕ × ℕ) (hp : ∀ k, (k, k) ≤ p k) :
    Tendsto (fun k => eLpNorm
      (u (p k).1 + u (p k).2 - (2 : ℝ) • f) 2 (πN n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun k => (p k).1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    exact hk.trans (hp k).1
  have h₂ : Tendsto (fun k => (p k).2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    exact hk.trans (hp k).2
  have ht : Tendsto (fun k =>
      eLpNorm (u (p k).1 - f) 2 (πN n) +
      eLpNorm (u (p k).2 - f) 2 (πN n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_add] using
      (hu.2.1.comp h₁).add (hu.2.1.comp h₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro k
  have heq : u (p k).1 + u (p k).2 - (2 : ℝ) • f =
      (u (p k).1 - f) + (u (p k).2 - f) := by
    rw [two_smul]
    abel
  change eLpNorm (u (p k).1 + u (p k).2 - (2 : ℝ) • f) 2 (πN n) ≤
    eLpNorm (u (p k).1 - f) 2 (πN n) +
    eLpNorm (u (p k).2 - f) 2 (πN n)
  rw [heq]
  exact eLpNorm_add_le (by norm_num)

theorem lower_sum (pre : PreEnergy q) (low : lscForm (relaxedForm q))
    {f : Field n} (hf : MemLp f 2 (πN n)) {u : ℕ → Field n} (hu : Recovers q f u)
    (hs : ∀ g, MemLp g 2 (πN n) → ∀ a : ℝ,
      relaxedForm q (a • g) = ENNReal.ofReal (a^2) * relaxedForm q g) :
    4 * relaxedForm q f ≤ liminf (fun p : ℕ × ℕ => q (u p.1 + u p.2)) atTop := by
  refine lower_of_diagonal_sequences _ _ ?_
  intro p hp
  let v : ℕ → Field n := fun k => u (p k).1 + u (p k).2
  have hv : ∀ k, ContDiff ℝ ∞ (v k) := by
    intro k
    exact (hu.1 (p k).1).add (hu.1 (p k).2)
  have ht : Tendsto (fun k => eLpNorm (v k - (2 : ℝ) • f) 2 (πN n))
      atTop (𝓝 0) :=
    recovery_sum_tendsto hf hu p hp
  have hscale : relaxedForm q ((2 : ℝ) • f) = 4 * relaxedForm q f := by
    rw [hs f hf, show (2 : ℝ) ^ 2 = (↑(4 : ℕ) : ℝ) by norm_num,
      ENNReal.ofReal_natCast] <;> norm_num
  rw [← hscale]
  change relaxedForm q ((2 : ℝ) • f) ≤ liminf (fun k => q (v k)) atTop
  let A := {w : ℕ → Field n // (∀ k, ContDiff ℝ ∞ (w k)) ∧
    Tendsto (fun k => eLpNorm (w k - (2 : ℝ) • f) 2 (πN n)) atTop (𝓝 0)}
  let w : A := ⟨v, hv, ht⟩
  unfold relaxedForm
  exact iInf_le (fun z : A => liminf (fun k => q (z.val k)) atTop) w

end ClosureForm

end Landau
