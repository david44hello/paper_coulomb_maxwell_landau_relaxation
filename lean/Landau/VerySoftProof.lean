-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftMoment
public import Landau.MasterProof
public import Landau.ExpMomentLifting

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Propositions 4.2(b) and 4.4 for the canonical solutions of Lemma 4.1. -/
theorem soft_moment_bounds (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    (∀ k : ℝ, 2 ≤ k → k ≤ kLinear α → VerySoftMoment (-2-α) k) ∧
    (∀ k : ℝ, kLinear α < k → k ≤ kStar α → CriticalMoment α k) := by
  have sem := landau_semigroup fr theory
    (show -3 ≤ -2-α by linarith) (by linarith)
  exact ⟨fun _ => Soft.linear_moment theory sem ha ha',
    fun _ => Soft.critical_moment theory sem ha ha'⟩

theorem coulomb_moments (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory) :
    VerySoftMoment (-3) (7/2) ∧ CriticalMoment 1 5 := by
  obtain ⟨h1,h2⟩ := soft_moment_bounds fr theory zero_lt_one le_rfl
  rw [show (-3:ℝ) = -2-1 by norm_num]
  exact ⟨h1 _ (by norm_num) (by norm_num [kLinear]),
    h2 _ (by norm_num [kLinear]) (by norm_num [kStar])⟩

/-- Theorem 5.5 with the explicit inputs for the static and evolution results. -/
theorem very_soft_relaxation
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    (∀ k, 1 + |(-2-α)|/2 < k → k ≤ kLinear α →
      SoftPower (-2-α) k ((2*k-2-|(-2-α)|)/|(-2-α)|)) ∧
    SoftPower (-2-α) (kLinear α) ((4-2*α)/(α*(2+α))) :=
  very_soft ha ha' (evolution_law theory (TimeStep.trotter_kato theory) (-2-α))
    (uniform_static be ber pcr sob s7 rows proj (by linarith) (by linarith))
    (soft_moment_bounds fr theory ha ha').1

theorem coulomb_relaxation
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory) :
    (∀ k : ℝ, 5 < 2*k → 2*k ≤ 7 → SoftPower (-3) k ((2*k-5)/3)) ∧
    SoftPower (-3) (7/2) (2/3) := by
  have law := evolution_law theory (TimeStep.trotter_kato theory) (-3)
  have stat := uniform_static be ber pcr sob s7 rows proj
    (show (-4:ℝ) ≤ -3 by norm_num) (by norm_num)
  refine ⟨?_,coulomb_seventh law stat (coulomb_moments fr theory).1⟩
  intro k hk hk'
  apply coulomb hk hk' law stat
  have hm := (soft_moment_bounds fr theory zero_lt_one le_rfl).1 k
    (by linarith) (by unfold kLinear; linarith)
  norm_num at hm
  exact hm

/-- Remark 5.6. At the Coulomb exponent the higher moment comparison
cannot give a larger power of decay than two thirds. -/
theorem higher_moments (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {k : ℝ} (hk : 7/2 < k) (hl : k ≤ 5) :
    CriticalMoment 1 k ∧
    (k-1)/2 * (3/(2*(k-1))) = 3/4 ∧
    (1 - (k-1)/2 * (3/(2*(k-1)))) / (3/(2*(k-1))) = (k-1)/6 ∧
    (k-1)/6 ≤ 2/3 ∧ ((k-1)/6 = 2/3 ↔ k = 5) := by
  have hp : 0 < k - 1 := by linarith
  have hm := (soft_moment_bounds fr theory zero_lt_one le_rfl).2 k
    (by norm_num [kLinear]; linarith) (by norm_num [kStar]; exact hl)
  have he : (k-1)/2 * (3/(2*(k-1))) = 3/4 := by field_simp; norm_num
  refine ⟨hm,he,?_,by linarith,by constructor <;> intro h <;> linarith⟩
  rw [he]
  field_simp
  <;> ring

end Landau
