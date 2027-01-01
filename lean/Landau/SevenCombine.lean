-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SevenGlobal

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem seven_constants {D B : ℝ} {H E I : ℝ≥0∞}
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hB : B ≤ 17/2 * log (1+D))
    (he : E ≤ ENNReal.ofReal (3/2 * D))
    (hi : I ≤ ENNReal.ofReal (120*(1+D)))
    (h : H ≤ ENNReal.ofReal (B + 3*toll (1+D)) + ENNReal.ofReal (420/(1+D)) * E +
      ENNReal.ofReal (10/(1+D)) * I) :
    H ≤ ENNReal.ofReal (39 * log (1+D) + 1860) := by
  have hs : 1 ≤ 1+D := le_add_of_nonneg_right hd
  have hl := log_nonneg hs
  have ht := toll_nonneg hs
  refine h.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_right he _))
    (mul_le_mul_right hi _)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 420/(1+D) * (3/2*D) ≤ 630 := by field_simp; linarith
  have h2 : 10/(1+D) * (120*(1+D)) = 1200 := by field_simp; ring
  unfold toll
  linarith

def SevenBase : Prop :=
  ∀ g : Field 5, positiveSmooth g → ∀ D : ℝ, 0 ≤ D →
    round (fun x => √(g x)) ≤ ENNReal.ofReal (3*D) →
    H (πN 5) g ≤ 17/2 * log (1+D)

def SevenMass : Prop :=
  ∀ F : Field 5, positiveSmooth F → ∀ D : ℝ, 0 ≤ D →
    production 0 F ≤ ENNReal.ofReal D →
    (∫⁻ x, ENNReal.ofReal (F x) / ENNReal.ofReal (collinearity x) ∂πN 5) ≤
      ENNReal.ofReal (120*(1+D))

theorem seven_smooth (hb : SevenBase) (hi : SevenMass) (fib : SevenFiber)
    (pr : Projected) : smoothSeven 39 1860 := by
  intro f hf hp hd D hD hc
  have := gas_probability 5
  let F := fun x => f x ^ 2
  have hF : positiveSmooth F := ⟨hf.pow 2,fun x => pow_pos (hp x) 2,hd⟩
  have hr : (fun x => √(F x)) = f := funext fun x => Real.sqrt_sq (hp x).le
  have hroot : ContDiff ℝ ∞ (fun x => √(F x)) := hr.symm ▸ hf
  have hcost : production 0 F ≤ ENNReal.ofReal D := by
    rw [smooth_production (angular_ibp _) hroot,hr,← energy_ordered hf]
    exact hc
  have he : reduced (fun x => √(F x)) ≤ ENNReal.ofReal (3/2*D) := by
    have h := (quadratic_consequences (F := F) hf hroot).2
    rw [show (Count 5-1)/4 = 3/2 by norm_num [Count]] at h
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact h.trans (mul_le_mul_right hcost _)
  obtain ⟨P,hP⟩ := pr 5 (by norm_num)
  have hq := P.preserve_positive hF
  have hqE : round (fun x => √(avg P.K F x)) ≤ ENNReal.ofReal (3*D) := by
    refine (hP.1 F hF).trans ((mul_le_mul_right he 2).trans ?_)
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      show 2*(3/2*D) = 3*D by ring]
  exact seven_constants hD (H_nonneg hq.2.2) (hb _ hq D hD hqE) he
    (hi F hF D hD hcost) (seven_global fib P hF (le_add_of_nonneg_right hD))

end Landau
