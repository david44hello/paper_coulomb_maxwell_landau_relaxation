-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma power_hasDerivAt (x p : ℝ) (h : x ≠ 0 ∨ 1 ≤ p) :
    HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x := by
  apply Real.hasDerivAt_rpow_const
  exact h

private lemma shifted_power_hasDerivAt (x p : ℝ) (hx : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  have h₁ : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    (hasDerivAt_id' x).const_add (1 : ℝ)
  have h₂ := power_hasDerivAt (1 + x) p (Or.inl hx.ne')
  simpa only [Function.comp_def, mul_one, one_mul, smul_eq_mul] using
    h₂.comp x h₁

theorem shifted_smooth {k : ℝ} (hk : 1 < k) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ ∀ x : ℝ, 0 ≤ x →
      φ x = (1+x)^k ∧ deriv φ x = k*(1+x)^(k-1) ∧
      deriv (deriv φ) x = k*(k-1)*(1+x)^(k-2) := by
  let ρ : ℝ → ℝ := fun x => Real.smoothTransition (4 * x + 2)
  have hρ : ContDiff ℝ 2 ρ := by
    have hs : ContDiff ℝ 2 Real.smoothTransition := by
      apply Real.smoothTransition.contDiff
    have ha : ContDiff ℝ 2 (fun x : ℝ => 4 * x + 2) := by
      fun_prop
    exact hs.comp ha
  have hρzero : ∀ x : ℝ, x ≤ -(1 / 2 : ℝ) → ρ x = 0 := by
    intro x hx
    change Real.smoothTransition (4 * x + 2) = 0
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  have hρone : ∀ x : ℝ, -(1 / 4 : ℝ) ≤ x → ρ x = 1 := by
    intro x hx
    change Real.smoothTransition (4 * x + 2) = 1
    apply Real.smoothTransition.one_of_one_le
    linarith
  let b : ℝ → ℝ := fun x => 1 + x * ρ x
  have hb : ContDiff ℝ 2 b := by
    exact contDiff_const.add (contDiff_id.mul hρ)
  have hbpos : ∀ x : ℝ, 0 < b x := by
    intro x
    change 0 < 1 + x * ρ x
    by_cases hx : x ≤ -(1 / 2 : ℝ)
    · rw [hρzero x hx, mul_zero, add_zero]
      exact zero_lt_one
    · have h₀ : 0 ≤ ρ x := by
        apply Real.smoothTransition.nonneg
      have h₁ : ρ x ≤ 1 := by
        apply Real.smoothTransition.le_one
      have hm := mul_nonneg (show 0 ≤ x + 1 / 2 by linarith) h₀
      linarith
  let φ : ℝ → ℝ := fun x => b x ^ k
  have hφ : ContDiff ℝ 2 φ := by
    have heq : φ = fun x => Real.exp (Real.log (b x) * k) := by
      funext x
      change b x ^ k = Real.exp (Real.log (b x) * k)
      rw [Real.rpow_def_of_pos (hbpos x)]
    rw [heq]
    have hlog : ContDiff ℝ 2 (fun x => Real.log (b x)) :=
      hb.log (fun x => (hbpos x).ne')
    have hc : ContDiff ℝ 2 (fun _ : ℝ => k) := contDiff_const
    exact (hlog.mul hc).exp
  have hval : ∀ x : ℝ, -(1 / 4 : ℝ) < x → φ x = (1 + x) ^ k := by
    intro x hx
    change (1 + x * ρ x) ^ k = (1 + x) ^ k
    rw [hρone x hx.le, mul_one]
  have hder : ∀ x : ℝ, -(1 / 4 : ℝ) < x →
      deriv φ x = k * (1 + x) ^ (k - 1) := by
    intro x hx
    have heq : φ =ᶠ[𝓝 x] (fun y : ℝ => (1 + y) ^ k) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hval y hy
    rw [heq.deriv_eq]
    exact (shifted_power_hasDerivAt x k (by linarith)).deriv
  refine ⟨φ, hφ, ?_⟩
  intro x hx
  have hx' : -(1 / 4 : ℝ) < x := by linarith
  refine ⟨hval x hx', hder x hx', ?_⟩
  have heq : deriv φ =ᶠ[𝓝 x] (fun y : ℝ => k * (1 + y) ^ (k - 1)) := by
    filter_upwards [Ioi_mem_nhds hx'] with y hy
    exact hder y hy
  rw [heq.deriv_eq]
  have hd := (shifted_power_hasDerivAt x (k - 1) (by linarith)).const_mul k
  rw [hd.deriv, show k - 1 - 1 = k - 2 by ring, mul_assoc]

private lemma power_contDiff_two {k : ℝ} (hk : 2 ≤ k) :
    ContDiff ℝ 2 (fun x : ℝ => x ^ k) := by
  have h₁ : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => y ^ k) (k * x ^ (k - 1)) x := by
    intro x
    exact power_hasDerivAt x k (Or.inr (by linarith))
  have h₂ : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => y ^ (k - 1))
        ((k - 1) * x ^ (k - 1 - 1)) x := by
    intro x
    exact power_hasDerivAt x (k - 1) (Or.inr (by linarith))
  have d₁ : deriv (fun y : ℝ => y ^ k) =
      fun x : ℝ => k * x ^ (k - 1) :=
    funext fun x => (h₁ x).deriv
  have d₂ : deriv (fun y : ℝ => y ^ (k - 1)) =
      fun x : ℝ => (k - 1) * x ^ (k - 1 - 1) :=
    funext fun x => (h₂ x).deriv
  have hc : Continuous (fun x : ℝ => x ^ (k - 1 - 1)) := by
    exact continuous_id.rpow_const (fun _ => Or.inr (by linarith))
  have hc₁ : ContDiff ℝ 1 (fun x : ℝ => x ^ (k - 1)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (h₂ x).differentiableAt, ?_⟩
    rw [d₂]
    exact continuous_const.mul hc
  have hd : ContDiff ℝ 1 (deriv (fun y : ℝ => y ^ k)) := by
    rw [d₁]
    exact contDiff_const.mul hc₁
  change ContDiff ℝ (1 + 1) (fun x : ℝ => x ^ k)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x => (h₁ x).differentiableAt, ?_⟩
  first
  | exact hd
  | exact ⟨by simp, hd⟩

theorem unshifted_smooth {k : ℝ} (hk : 2 ≤ k) :
    ContDiff ℝ 2 (fun x : ℝ => x^k) ∧
      ∀ x : ℝ, 0 ≤ x →
      deriv (fun y : ℝ => y^k) x = k*x^(k-1) ∧
      deriv (deriv (fun y : ℝ => y^k)) x = k*(k-1)*x^(k-2) := by
  have hder : deriv (fun y : ℝ => y ^ k) =
      fun x : ℝ => k * x ^ (k - 1) := by
    funext x
    exact (power_hasDerivAt x k (Or.inr (by linarith))).deriv
  refine ⟨power_contDiff_two hk, ?_⟩
  intro x hx
  refine ⟨congrFun hder x, ?_⟩
  rw [hder]
  have hd := (power_hasDerivAt x (k - 1) (Or.inr (by linarith))).const_mul k
  rw [hd.deriv, show k - 1 - 1 = k - 2 by ring, mul_assoc]

end Landau
