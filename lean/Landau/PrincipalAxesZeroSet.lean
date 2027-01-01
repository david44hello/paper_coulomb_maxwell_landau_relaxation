-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

private lemma isolated_zeros_countable {g : ℝ → ℝ}
    (hi : ∀ x : ℝ, ∀ᶠ y in 𝓝[≠] x, g y ≠ 0) :
    Set.Countable {x : ℝ | g x = 0} := by
  let S : ℚ × ℚ → Set ℝ := fun p =>
    {y : ℝ | y ∈ Ioo (p.1 : ℝ) (p.2 : ℝ) ∧ g y = 0}
  refine (Set.countable_range (fun p : ℚ × ℚ => sInf (S p))).mono ?_
  intro x hx
  change g x = 0 at hx
  have hn := eventually_nhdsWithin_iff.mp (hi x)
  change {y : ℝ | y ≠ x → g y ≠ 0} ∈ 𝓝 x at hn
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hax
  obtain ⟨r, hxr, hrb⟩ := exists_rat_btwn hxb
  have hs : S (q, r) = {x} := by
    ext y
    change (y ∈ Ioo (q : ℝ) (r : ℝ) ∧ g y = 0) ↔ y ∈ ({x} : Set ℝ)
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hy0⟩
      have hyab : y ∈ Ioo a b :=
        ⟨haq.trans hy.1, hy.2.trans hrb⟩
      by_contra hyx
      exact hab hyab hyx hy0
    · rintro rfl
      exact ⟨⟨hqx, hxr⟩, hx⟩
  refine ⟨(q, r), ?_⟩
  change sInf (S (q, r)) = x
  rw [hs, csInf_singleton]

theorem analytic_line_null {g : ℝ → ℝ} (ha : AnalyticOnNhd ℝ g univ)
    (h : g 1 ≠ 0) : ∀ᵐ t : ℝ ∂volume, g t ≠ 0 := by
  have hn : ¬ EqOn g 0 (univ : Set ℝ) := by
    intro hz
    exact h (hz (mem_univ 1))
  have hi : ∀ x : ℝ, ∀ᶠ y in 𝓝[≠] x, g y ≠ 0 := by
    intro x
    by_contra hne
    have hfreq : ∃ᶠ y in 𝓝[≠] x, g y = 0 := hne
    exact hn (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ x) hfreq)
  rw [ae_iff]
  simpa only [ne_eq, not_not] using
    (isolated_zeros_countable hi).measure_zero (volume : Measure ℝ)

end PrincipalAxes

end Landau
