-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma scale_root {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (x ^ (1 / a)) ^ a = x := by
  rw [← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]

private lemma scale_entropy_bound {x T H R : ℝ}
    (ha : 0 < α) (hx : 0 < x) (hT : 0 < T) (hH : 0 ≤ H) (hR : 0 < R)
    (hle : H ^ (α*x/4) * T ^ (x/2) ≤ R ^ x) :
    H * T ^ (2/α) ≤ R ^ (4/α) := by
  have hp : 0 ≤ 4 / (α*x) := by positivity
  have h := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hH (α*x/4))
      (Real.rpow_nonneg hT.le (x/2))) hle hp
  have eH : α*x/4 * (4/(α*x)) = 1 := by
    field_simp <;> ring
  have eT : x/2 * (4/(α*x)) = 2/α := by
    field_simp <;> ring
  have eR : x * (4/(α*x)) = 4/α := by
    field_simp <;> ring
  rw [Real.mul_rpow (Real.rpow_nonneg hH (α*x/4))
        (Real.rpow_nonneg hT.le (x/2)),
      ← Real.rpow_mul hH, ← Real.rpow_mul hT.le,
      ← Real.rpow_mul hR.le, eH, eT, eR, Real.rpow_one] at h
  exact h

private lemma scale_cost_bound {q A T H R : ℝ}
    (ha : 0 < α) (hA : 0 < A) (hT : 0 < T) (hR : 0 < R)
    (he : k-1 + (k-q)*(2-α)/α = 4/α)
    (hHT : H * T ^ (2/α) ≤ R ^ (4/α)) :
    ((A * R ^ (q-k) * T) ^ (1/α)) ^ (2-α) * T * H ≤
      A ^ ((2-α)/α) * R ^ (k-1) := by
  let p : ℝ := (2-α)/α
  have hp : 1/α * (2-α) = p := by
    dsimp [p]
    ring
  have ht : p + 1 = 2/α := by
    dsimp [p]
    field_simp <;> ring
  have hr : (q-k)*p + 4/α = k-1 := by
    dsimp [p]
    rw [← he]
    ring
  have hTpow : T ^ p * T = T ^ (2/α) := by
    rw [← ht, Real.rpow_add hT, Real.rpow_one]
  have hRq : 0 < R ^ (q-k) := Real.rpow_pos_of_pos hR _
  calc
    ((A * R ^ (q-k) * T) ^ (1/α)) ^ (2-α) * T * H =
        (A ^ p * R ^ ((q-k)*p)) * (H * T ^ (2/α)) := by
      rw [← Real.rpow_mul (mul_pos (mul_pos hA hRq) hT).le, hp,
          Real.mul_rpow (mul_pos hA hRq).le hT.le,
          Real.mul_rpow hA.le hRq.le,
          ← Real.rpow_mul hR.le, ← hTpow]
      ring
    _ ≤ (A ^ p * R ^ ((q-k)*p)) * R ^ (4/α) := by
      exact mul_le_mul_of_nonneg_left hHT
        (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hR.le _))
    _ = A ^ ((2-α)/α) * R ^ (k-1) := by
      rw [mul_assoc, ← Real.rpow_add hR, hr]

theorem choose_scale (ha : 0 < α) (ha' : α ≤ 1)
    {q : ℝ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hu : q ≤ k)
    (he : k-1 + (k-q)*(2-α)/α = 4/α)
    {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ T H : ℝ, 0 < T → 0 ≤ H →
    ∃ R Λ : ℝ, 0 < R ∧ 0 < Λ ∧
      C * Λ^(-α) * R^(q-k) * T ≤ 1/4 ∧
      2*((C + 4*C*Λ^(-α)*R^(q-1))*T + (4*C*Λ^(2-α)*T)*H) ≤
        D*(T + H^(α*(k-1)/4)*T^((k-1)/2)) := by
  refine ⟨2 * (C + 1 + 4*C*(4*C)^((2-α)/α)), by positivity, ?_⟩
  intro T H hT hH
  have hk1 : 0 < k-1 := by linarith
  let S : ℝ := T + H^(α*(k-1)/4)*T^((k-1)/2)
  have hterm : 0 ≤ H^(α*(k-1)/4)*T^((k-1)/2) :=
    mul_nonneg (Real.rpow_nonneg hH _) (Real.rpow_nonneg hT.le _)
  have hS : 0 < S := add_pos_of_pos_of_nonneg hT hterm
  have hTS : T ≤ S := le_add_of_nonneg_right hterm
  let R : ℝ := S ^ (1/(k-1))
  have hR : 0 < R := Real.rpow_pos_of_pos hS _
  have hRS : R ^ (k-1) = S := scale_root hS hk1
  have hbase : 0 < 4*C*R^(q-k)*T :=
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hR _)) hT
  let Λ : ℝ := (4*C*R^(q-k)*T)^(1/α)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hbase _
  have hΛa : Λ ^ α = 4*C*R^(q-k)*T := scale_root hbase ha
  have hsmall : C * Λ^(-α) * R^(q-k) * T = 1/4 := by
    rw [Real.rpow_neg hΛ.le]
    calc
      C * (Λ ^ α)⁻¹ * R^(q-k) * T =
          1/4 * ((Λ ^ α)⁻¹ * (4*C*R^(q-k)*T)) := by ring
      _ = 1/4 := by
        rw [← hΛa, inv_mul_cancel₀ (Real.rpow_pos_of_pos hΛ α).ne', mul_one]
  refine ⟨R, Λ, hR, hΛ, hsmall.le, ?_⟩
  have hmid : 4*C*Λ^(-α)*R^(q-1)*T = S := by
    calc
      4*C*Λ^(-α)*R^(q-1)*T =
          4 * (C * Λ^(-α) * R^(q-k) * T) * R^(k-1) := by
        rw [show q-1 = q-k + (k-1) by ring, Real.rpow_add hR]
        ring
      _ = S := by
        rw [hsmall, hRS]
        ring
  have hdom : H^(α*(k-1)/4)*T^((k-1)/2) ≤ R^(k-1) := by
    rw [hRS]
    exact le_add_of_nonneg_left hT.le
  have hHT : H * T^(2/α) ≤ R^(4/α) :=
    scale_entropy_bound ha hk1 hT hH hR hdom
  have hlarge : Λ^(2-α)*T*H ≤ (4*C)^((2-α)/α) * S := by
    rw [← hRS]
    exact scale_cost_bound ha (show 0 < 4*C by positivity) hT hR he hHT
  have hCT : C*T ≤ C*S := mul_le_mul_of_nonneg_left hTS hc.le
  calc
    2*((C + 4*C*Λ^(-α)*R^(q-1))*T + (4*C*Λ^(2-α)*T)*H) =
        2*(C*T + S + 4*C*(Λ^(2-α)*T*H)) := by
      rw [add_mul, hmid]
      ring
    _ ≤ 2*(C*S + S + 4*C*((4*C)^((2-α)/α)*S)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hCT (le_refl S))
          (mul_le_mul_of_nonneg_left hlarge (by positivity))) (by norm_num)
    _ = 2 * (C + 1 + 4*C*(4*C)^((2-α)/α)) * S := by ring

end Soft

end Landau
