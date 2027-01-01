-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

theorem add_steps (hu : Generated Q U) (hf : MemLp f 2 (πN n))
    (hg : MemLp g 2 (πN n)) (hh : 0 < h) (he : 0 < η) (m : ℕ)
    (hb : ∀ s : ℝ, 0 ≤ s → s < m*h →
      eLpNorm (U (s+h) f - U s f - h • g) 2 (πN n) ≤ ENNReal.ofReal (h*(4*η))) :
    eLpNorm (U (m*h) f - f - (m*h) • g) 2 (πN n) ≤ ENNReal.ofReal (m*h*(4*η)) := by
  revert hb
  induction m with
  | zero =>
    intro hb
    simp [hu.start]
  | succ m ih =>
    intro hb
    have hsucc : ((m.succ : ℕ) : ℝ) * h = (m : ℝ) * h + h := by
      rw [Nat.cast_succ, add_mul, one_mul]
    rw [hsucc] at hb ⊢
    have hmh : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh.le
    have hlt : (m : ℝ) * h < (m : ℝ) * h + h :=
      lt_add_of_pos_right _ hh
    have hold := ih (fun s hs hsm => hb s hs (hsm.trans hlt))
    have hlast := hb ((m : ℝ) * h) hmh hlt
    have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have hsplit :
        U ((m : ℝ) * h + h) f - f - ((m : ℝ) * h + h) • g =
          (U ((m : ℝ) * h) f - f - ((m : ℝ) * h) • g) +
          (U ((m : ℝ) * h + h) f - U ((m : ℝ) * h) f - h • g) := by
      rw [add_smul]
      abel
    have h4 : 0 ≤ 4 * η := by positivity
    rw [hsplit, add_mul, ENNReal.ofReal_add (mul_nonneg hmh h4)
      (mul_nonneg hh.le h4)]
    refine le_trans (eLpNorm_add_le hp) ?_
    exact add_le_add hold hlast

end GeneratorLimit

end Landau
