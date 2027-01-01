-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.PeelRawLocal
public import Landau.PeelAvgCharge
public import Landau.PeelMaxwell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

theorem orbit_raw {C : ℝ} (hc : 0 < C) (hm : MaxwellLSI C) (hk : 4 ≤ k)
    (hψ : MarkCut L ψ) (r : Frame A k) (a : Data A)
    (hu : ContDiff ℝ ∞ u) (hf : ∀ x, 0 < u x) :
    rawH (bulk u ψ A ∘ fill r a) ≤
      2*C / (Count k-1) * avg r (slowCharge u ψ A) a := by
  have hw : 0 ≤ fastWeight ψ A (fill r a 0) :=
    (bulk_weight hψ A (fill r a 0)).1
  rw [charge_slice r a hψ hu]
  by_cases ha : observed a ≤ 3/2 * Count n
  · have hs : ContDiff ℝ ∞ (slowField u ψ A) := by
      unfold slowField
      exact hu.mul (slow_smooth hψ A)
    have hs' : ContDiff ℝ ∞ (slowField u ψ A ∘ fill r a) :=
      hs.comp (r.fill_smooth a)
    have hp : ∀ y, 0 ≤ (slowField u ψ A ∘ fill r a) y := by
      intro y
      exact mul_nonneg (hf (fill r a y)).le
        (mark_slow_range hψ A (fill r a y)).1
    rw [bulk_identify hψ r a hu ha,
      mul_left_comm (2 * C / (Count k - 1))]
    exact mul_le_mul_of_nonneg_left (raw_maxwell hc hm hk hs' hp) hw
  · have hz : bulk u ψ A ∘ fill r a = fun _ : Gas k => (0 : ℝ) := by
      funext y
      have hout : fill r a y ∉ admissible A := by
        change ¬ markEnergy A (fill r a y) ≤ 3/2 * Count n
        rw [r.load_fill a y]
        exact ha
      simp [Function.comp_apply, bulk, sector, hout]
    have hzero : rawH (bulk u ψ A ∘ fill r a) = 0 := by
      rw [hz]
      simp [rawH, H]
    have hden : 0 ≤ Count k - 1 := by
      apply sub_nonneg.mpr
      unfold Count
      exact_mod_cast (show 1 ≤ k + 2 by omega)
    rw [hzero]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc.le) hden)
      (mul_nonneg hw (sqCost_nonneg _))

end Peel

end Landau
