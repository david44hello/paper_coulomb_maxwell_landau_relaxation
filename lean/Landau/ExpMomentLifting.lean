-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Balance
public import Landau.Geometry
public import Landau.MomentShift

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma twice_shifted_le {m : ℕ} {k : ℝ} (hk : 1 < k)
    {F : Field m} (hf : Density (πN m) F) :
    2 * shifted F k ≤ (2 : ℝ) ^ k * (moment (πN m) F k + 1) := by
  have hp := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 : ℝ) (k - 1)
  rw [Real.rpow_one, show (1 : ℝ) + (k - 1) = k by ring] at hp
  calc
    2 * shifted F k ≤
        2 * ((2 : ℝ) ^ (k - 1) * (1 + moment (πN m) F k)) :=
      mul_le_mul_of_nonneg_left (moment_sandwich hk hf).2 (by norm_num)
    _ = (2 : ℝ) ^ k * (moment (πN m) F k + 1) := by
      rw [← mul_assoc, ← hp, add_comm (1 : ℝ) (moment (πN m) F k)]

theorem critical_endpoint (hm : CriticalMoment 1 5) (hl : EvolutionLaw (-3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-3) F → Good (F 0) →
      ∀ t, 0 ≤ t → moment (πN m) (F t) 5 ≤ 32 * (moment (πN m) (F 0) 5 + 1) +
        C * (t + h (πN m) (F 0) * t^2) := by
  obtain ⟨C, hC, hbound⟩ := hm
  refine ⟨C, hC, ?_⟩
  intro m hm2 F he hF t ht
  have hk : (1 : ℝ) < 5 := by norm_num
  have hFt := (hl.symm (m := m) (by omega) F he hF t ht).1
  have he' : evolves (-2 - (1 : ℝ)) F := by
    rw [show (-2 - (1 : ℝ)) = -3 by norm_num]
    exact he
  have hstep := hbound m hm2 F he' hF t ht
  rw [show (1 : ℝ) * (5 - 1) / 4 = 1 by norm_num,
      show ((5 : ℝ) - 1) / 2 = 2 by norm_num,
      Real.rpow_one, Real.rpow_two] at hstep
  have hi := twice_shifted_le hk hF.1
  have hp : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    calc
      (2 : ℝ) ^ (5 : ℝ) = (2 : ℝ) ^ ((5 : ℕ) : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (5 : ℕ) := Real.rpow_natCast _ _
      _ = 32 := by norm_num
  rw [hp] at hi
  exact (moment_sandwich hk hFt).1.trans
    (hstep.trans (add_le_add hi (le_refl _)))

theorem linear_endpoint (hm : VerySoftMoment (-3) (7/2)) (hl : EvolutionLaw (-3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ F : Path m, evolves (-3) F → Good (F 0) →
      ∀ t, 0 ≤ t → moment (πN m) (F t) (7/2) ≤
        (2:ℝ)^(7/2:ℝ) * (moment (πN m) (F 0) (7/2) + 1) +
        C * (1+h (πN m) (F 0)) * t := by
  obtain ⟨C, hC, hbound⟩ := hm
  refine ⟨C, hC, ?_⟩
  intro m hm2 F he hF t ht
  have hk : (1 : ℝ) < 7 / 2 := by norm_num
  have hFt := (hl.symm (m := m) (by omega) F he hF t ht).1
  have hstep := hbound m hm2 F he hF t ht
  have hi := twice_shifted_le hk hF.1
  exact (moment_sandwich hk hFt).1.trans
    (hstep.trans (add_le_add hi (le_refl _)))

end Landau
