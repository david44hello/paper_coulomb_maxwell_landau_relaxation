-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.PowPair
public import Landau.GaussianPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma middle_factor_bound {s r : ℝ} (ha : 0 < α) (hΛ : 0 < Λ)
    (hs : 0 < s) (hr : Λ^2 * s ^ (-σ) ≤ r) :
    r ^ (-α/2) ≤ Λ ^ (-α) * s ^ (α*σ/2) := by
  have hb : 0 < Λ^2 * s ^ (-σ) := by positivity
  calc
    r ^ (-α/2) ≤ (Λ^2 * s ^ (-σ)) ^ (-α/2) :=
      Real.rpow_le_rpow_of_nonpos hb hr (by linarith)
    _ = Λ ^ (-α) * s ^ (α*σ/2) := by
      rw [Real.mul_rpow (sq_nonneg Λ) (Real.rpow_nonneg hs.le (-σ)),
        ← Real.rpow_natCast Λ 2, ← Real.rpow_mul hΛ.le,
        ← Real.rpow_mul hs.le]
      rw [show ((2 : ℕ) : ℝ) * (-α/2) = -α by
            push_cast
            ring,
          show (-σ) * (-α/2) = α*σ/2 by ring]

private lemma middle_pair_factor (α : ℝ) (he : 0 < ε)
    (φ : ℝ → ℝ) (v w : V) :
    pairQ (-2-α) ε φ v w =
      pairQ (-2) ε φ v w * (‖v-w‖^2 + ε) ^ (-α/2) := by
  have hr : 0 < ‖v-w‖^2 + ε := by positivity
  unfold pairQ
  rw [show (-2-α)/2 = (-2 : ℝ)/2 + (-α/2) by ring,
    Real.rpow_add hr]
  ring

private lemma middle_base_upper (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, testPower k φ → ∀ ε : ℝ, 0 < ε →
      ∀ v w : V, pairQ (-2) ε φ v w ≤ C * size v w ^ (k-1) := by
  obtain ⟨C, hC, hpair⟩ :=
    power_pair_upper (γ := -2) (show 1 < k by linarith) le_rfl (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro φ hφ ε he v w
  have hv : 0 < weight v := by
    unfold weight
    positivity
  have hw : 0 < weight w := by
    unfold weight
    positivity
  have hS : 0 < size v w := add_pos hv hw
  have hvs : weight v ≤ size v w := le_add_of_nonneg_right hw.le
  have hws : weight w ≤ size v w := le_add_of_nonneg_left hv.le
  let p : ℝ := (k + (-2 : ℝ)/2)/2
  have hp : 0 ≤ p := by
    dsimp [p]
    linarith
  have hsum : p + p = k - 1 := by
    dsimp [p]
    ring
  have hbase : pairQ (-2) ε φ v w ≤ C * weight v ^ p * weight w ^ p := by
    have h := hpair φ 1 (by norm_num) le_rfl hφ.2.1 ε he
    rcases le_total ‖w‖ ‖v‖ with hle | hle
    · exact h v w hle
    · rw [q_symm (-2) ε φ v w, mul_right_comm C]
      exact h w v hle
  calc
    pairQ (-2) ε φ v w ≤ C * weight v ^ p * weight w ^ p := hbase
    _ ≤ C * size v w ^ p * size v w ^ p := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le hvs hp) hC.le)
        (Real.rpow_le_rpow hw.le hws hp)
        (Real.rpow_nonneg hw.le p)
        (mul_nonneg hC.le (Real.rpow_nonneg hS.le p))
    _ = C * size v w ^ (k-1) := by
      rw [mul_assoc, ← Real.rpow_add hS, hsum]

theorem middle_upper (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) (hs : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, testPower k φ → ∀ ε : ℝ, 0 < ε → ∀ Λ : ℝ, 0 < Λ →
      ∀ v w : V, Λ^2 * size v w ^ (-σ) ≤ ‖v-w‖^2 →
      pairQ (-2-α) ε φ v w ≤ C * Λ^(-α) * size v w ^ (midPower k α σ + 1) := by
  obtain ⟨C, hC, hbase⟩ := middle_base_upper hk
  refine ⟨C, hC, ?_⟩
  intro φ hφ ε he Λ hΛ v w hdist
  have hS : 0 < size v w := by
    unfold size weight
    positivity
  have hr : 0 < ‖v-w‖^2 + ε := by positivity
  have hcut : Λ^2 * size v w ^ (-σ) ≤ ‖v-w‖^2 + ε :=
    hdist.trans (le_add_of_nonneg_right he.le)
  have hfactor := middle_factor_bound ha hΛ hS hcut
  have hexp : k - 1 + α*σ/2 = midPower k α σ + 1 := by
    unfold midPower
    ring
  calc
    pairQ (-2-α) ε φ v w =
        pairQ (-2) ε φ v w * (‖v-w‖^2 + ε) ^ (-α/2) :=
      middle_pair_factor α he φ v w
    _ ≤ (C * size v w ^ (k-1)) * (Λ^(-α) * size v w ^ (α*σ/2)) := by
      exact mul_le_mul (hbase φ hφ ε he v w) hfactor
        (Real.rpow_nonneg hr.le _)
        (mul_nonneg hC.le (Real.rpow_nonneg hS.le _))
    _ = C * Λ^(-α) * (size v w ^ (k-1) * size v w ^ (α*σ/2)) := by
      ring
    _ = C * Λ^(-α) * size v w ^ (midPower k α σ + 1) := by
      rw [← Real.rpow_add hS, hexp]

end Soft

end Landau
