-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Normalize
public import Landau.GasReference
public import Landau.EntropyBasic
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem shell_compact (n : ℕ) : IsCompact (shell n) := by
  have hE : Continuous (fun x : Gas n => energy x) := by
    unfold energy
    fun_prop
  have hS : Continuous (fun x : Gas n => ∑ i, x i) := by
    fun_prop
  have h₁ : IsClosed {x : Gas n | energy x = 3 * Count n} :=
    isClosed_eq hE continuous_const
  have h₂ : IsClosed {x : Gas n | ∑ i, x i = 0} :=
    isClosed_eq hS continuous_const
  have hc : IsClosed (shell n) := h₁.inter h₂
  refine (isCompact_closedBall (0 : Gas n) (√(3 * Count n))).of_isClosed_subset hc ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  have hi : ‖x i‖ ^ 2 ≤ energy x := by
    unfold energy
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (hi.trans_eq hx.1)

private lemma continuous_shell_bdd {n : ℕ} {g : Gas n → ℝ}
    (hg : Continuous g) : Bdd (πN n) g := by
  obtain ⟨C, hC⟩ := ((shell_compact n).image hg).bddAbove
  refine ⟨C, ?_⟩
  filter_upwards [gas_shell n] with x hx
  exact hC ⟨x, hx, rfl⟩

theorem shell_bounded {n : ℕ} {E : Type} [NormedAddCommGroup E]
    {f : Gas n → E} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (πN n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  obtain ⟨C, hC⟩ := continuous_shell_bdd hf.norm
  exact MemLp.of_bound hf.aestronglyMeasurable C hC

theorem normal_data {n : ℕ} {f : Field n} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (he : 0 < ε) :
    0 < normalizer f ε ∧ Density (πN n) (regularDensity f ε) ∧
    FiniteH (πN n) (regularDensity f ε) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hcont : Continuous (fun x => (f x) ^ 2 + ε) :=
    (hf.continuous.pow 2).add continuous_const
  have hint : Integrable (fun x => (f x) ^ 2 + ε) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hcont 1)
  have hpos : 0 < normalizer f ε := by
    have hle : (∫ _x : Gas n, ε ∂πN n) ≤ normalizer f ε := by
      unfold normalizer
      apply integral_mono (integrable_const ε) hint
      intro x
      exact le_add_of_nonneg_left (sq_nonneg (f x))
    apply lt_of_lt_of_le he
    simpa [integral_const] using hle
  have hreg : Continuous (regularDensity f ε) := by
    unfold regularDensity
    exact hcont.div_const _
  have hd : Density (πN n) (regularDensity f ε) := by
    refine ⟨hreg.measurable, ?_, ?_⟩
    · apply Filter.Eventually.of_forall
      intro x
      exact div_nonneg (add_nonneg (sq_nonneg (f x)) he.le) hpos.le
    · unfold regularDensity
      simp only [div_eq_mul_inv, integral_mul_const]
      exact mul_inv_cancel₀ hpos.ne'
  exact ⟨hpos, hd, finite_of_bdd hd (continuous_shell_bdd hreg)⟩

end Landau
