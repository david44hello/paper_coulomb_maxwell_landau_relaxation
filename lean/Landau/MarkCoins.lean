-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem mark_coins {n : ℕ} (p : ℝ → ℝ) (hp : ∀ s, p s ∈ Icc (0:ℝ) 1) (x : Gas n) :
    (∑ J : Finset (Idx n), maskWeight p J x) = 1 ∧
    (∑ J : Finset (Idx n), -(maskWeight p J x * log (maskWeight p J x))) =
      ∑ i, (-(p (‖x i‖^2)*log (p (‖x i‖^2))) -
        (1-p (‖x i‖^2))*log (1-p (‖x i‖^2))) := by
  let e : Finset (Idx n) ≃ (Idx n → Bool) :=
    { toFun := fun J i => decide (i ∉ J)
      invFun := fun s => Finset.univ.filter (fun i => s i = false)
      left_inv := by
        intro J
        ext i
        by_cases hi : i ∈ J <;> simp [hi]
      right_inv := by
        intro s
        funext i
        cases hi : s i <;> simp [hi] }
  let q : Idx n → ℝ := fun i => p (‖x i‖^2)
  let K : (Idx n → Bool) → ℝ :=
    fun s => ∏ i, if s i then q i else 1 - q i
  have hK (J : Finset (Idx n)) : maskWeight p J x = K (e J) := by
    unfold maskWeight
    dsimp only [K]
    apply Finset.prod_congr rfl
    intro i _
    change (if i ∈ J then 1 - q i else q i) =
      (if decide (i ∉ J) then q i else 1 - q i)
    by_cases hi : i ∈ J <;> simp [hi]
  have hsum (f : ℝ → ℝ) :
      (∑ J : Finset (Idx n), f (maskWeight p J x)) =
        ∑ s : Idx n → Bool, f (K s) := by
    simp only [hK]
    exact Equiv.sum_comp e (fun s => f (K s))
  have hc := coin_entropy q (fun i => hp (‖x i‖^2))
  exact ⟨(hsum (fun t => t)).trans hc.1,
    (hsum (fun t => -(t * log t))).trans hc.2⟩

end Landau
