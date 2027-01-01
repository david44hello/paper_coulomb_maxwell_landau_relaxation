-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

theorem continuous_traceVector (c t : ℝ) (Y : Fin 3 → Gas n → Gas n)
    (hY : ∀ k, Continuous (Y k)) :
    Continuous (fun z : Gas n × Jet n => traceVector c t Y z.1 z.2) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] V :=
    { toFun := fun f => WithLp.toLp 2 f
      map_add' := by
        intro f g
        rfl
      map_smul' := by
        intro a f
        rfl }
  let F : Gas n × Jet n → Fin 3 → ℝ :=
    fun z k => c * ∑ m, inner ℝ (z.2.2 m) (t • Y k z.1 m)
  have hF : Continuous F := by
    unfold F
    apply continuous_pi
    intro k
    have hk : Continuous (Y k) := hY k
    fun_prop
  exact L.continuous_of_finiteDimensional.comp hF

private lemma traceVector_smul (c t : ℝ) (Y : Fin 3 → Gas n → Gas n)
    (x : Gas n) (a : ℝ) (p : Jet n) :
    traceVector c t Y x (a • p) = a • traceVector c t Y x p := by
  ext k
  change c * (∑ m, inner ℝ (a • p.2 m) (t • Y k x m)) =
    a * (c * ∑ m, inner ℝ (p.2 m) (t • Y k x m))
  simp only [real_inner_smul_left, ← Finset.mul_sum]
  ring

theorem trace_bound (c t : ℝ) (Y : Fin 3 → Gas n → Gas n)
    (hY : ∀ k, Continuous (Y k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ shell n, ∀ p : Jet n, ‖traceVector c t Y x p‖ ≤ C * ‖p‖ := by
  letI : ProperSpace (Jet n) := FiniteDimensional.proper ℝ (Jet n)
  have hK : IsCompact (shell n ×ˢ Metric.closedBall (0 : Jet n) 1) :=
    (shell_compact n).prod (isCompact_closedBall (0 : Jet n) 1)
  obtain ⟨C, hC⟩ :=
    (hK.image (continuous_traceVector c t Y hY).norm).bddAbove
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x hx p
  let q : Jet n := ‖p‖⁻¹ • p
  have hq : q ∈ Metric.closedBall (0 : Jet n) 1 ∧ ‖p‖ • q = p := by
    by_cases hp : p = 0
    · simp [q, hp, Metric.mem_closedBall]
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_mul_cancel₀ hpos.ne').le
    · dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hb : ‖traceVector c t Y x q‖ ≤ C :=
    hC ⟨(x, q), ⟨hx, hq.1⟩, rfl⟩
  calc
    ‖traceVector c t Y x p‖ = ‖‖p‖ • traceVector c t Y x q‖ := by
      rw [← traceVector_smul, hq.2]
    _ = ‖traceVector c t Y x q‖ * ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg p), mul_comm]
    _ ≤ max 0 C * ‖p‖ :=
      mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (norm_nonneg p)

end TraceL2

end Landau
