-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma radial_deriv_contDiff {φ : ℝ → ℝ} (hp : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (deriv φ) := by
  have hp' : ContDiff ℝ (1 + 1) φ := by
    simpa only [one_add_one_eq_two] using hp
  rw [contDiff_succ_iff_deriv] at hp'
  first
  | exact hp'.2.2
  | exact hp'.2

private lemma radial_second_bound {φ : ℝ → ℝ} (hp : ContDiff ℝ 2 φ) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ t ∈ Icc (0 : ℝ) (R ^ 2), |deriv (deriv φ) t| ≤ M := by
  have h₁ : ContDiff ℝ 1 (deriv φ) := radial_deriv_contDiff hp
  have h₂ : Continuous (deriv (deriv φ)) :=
    h₁.continuous_deriv le_rfl
  have hc : Continuous (fun t => |deriv (deriv φ) t|) := h₂.abs
  have hne : (Icc (0 : ℝ) (R ^ 2)).Nonempty :=
    ⟨0, le_rfl, sq_nonneg R⟩
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨|deriv (deriv φ) z| + 1, by positivity, ?_⟩
  intro t ht
  have ht' : |deriv (deriv φ) t| ≤ |deriv (deriv φ) z| := hz ht
  exact ht'.trans (le_add_of_nonneg_right zero_le_one)

private lemma radial_deriv_lipschitz {φ : ℝ → ℝ} (hp : ContDiff ℝ 2 φ)
    {R M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) (R ^ 2), |deriv (deriv φ) t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (R ^ 2))
    (hy : y ∈ Icc (0 : ℝ) (R ^ 2)) :
    |deriv φ x - deriv φ y| ≤ M * |x - y| := by
  have h₁ : ContDiff ℝ 1 (deriv φ) := radial_deriv_contDiff hp
  have hd : Differentiable ℝ (deriv φ) := h₁.differentiable one_ne_zero
  have hb : ∀ t ∈ Icc (0 : ℝ) (R ^ 2), ‖deriv (deriv φ) t‖ ≤ M := by
    intro t ht
    simpa only [Real.norm_eq_abs] using hM t ht
  have hs : Convex ℝ (Icc (0 : ℝ) (R ^ 2)) := convex_Icc _ _
  simpa only [Real.norm_eq_abs] using
    hs.norm_image_sub_le_of_norm_deriv_le (fun t _ => hd t) hb hy hx

private lemma radial_sq_sub_le {R : ℝ} {v w : V}
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |‖v‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * R * ‖v - w‖ := by
  have hsum : ‖v‖ + ‖w‖ ≤ 2 * R := by linarith
  have hR : 0 ≤ 2 * R := (add_nonneg (norm_nonneg v) (norm_nonneg w)).trans hsum
  rw [show ‖v‖ ^ 2 - ‖w‖ ^ 2 = (‖v‖ + ‖w‖) * (‖v‖ - ‖w‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg w))]
  exact mul_le_mul hsum (abs_norm_sub_norm_le v w) (abs_nonneg _) hR

private lemma radial_norm_sq_dot (v : V) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, dotProduct, ← pow_two]

private lemma radial_cross_sq_le {R : ℝ} (v w : V) (hw : ‖w‖ ≤ R) :
    ‖cross v w‖ ^ 2 ≤ ‖v - w‖ ^ 2 * R ^ 2 := by
  have hid : ‖cross v w‖ ^ 2 =
      ‖v - w‖ ^ 2 * ‖w‖ ^ 2 - ((v - w).ofLp ⬝ᵥ w.ofLp) ^ 2 := by
    rw [radial_norm_sq_dot, radial_norm_sq_dot, radial_norm_sq_dot]
    change (v.ofLp ⨯₃ w.ofLp) ⬝ᵥ (v.ofLp ⨯₃ w.ofLp) =
      ((v.ofLp - w.ofLp) ⬝ᵥ (v.ofLp - w.ofLp)) * (w.ofLp ⬝ᵥ w.ofLp) -
        ((v.ofLp - w.ofLp) ⬝ᵥ w.ofLp) ^ 2
    rw [cross_dot_cross]
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  rw [hid]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) hw 2) (sq_nonneg _))

private lemma radial_bracket_le {M R r a b d e k : ℝ}
    (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hd : |d| ≤ M * |e|) (he : |e| ≤ 2 * R * r)
    (hk : 0 ≤ k) (hk' : k ≤ r ^ 2 * R ^ 2) :
    |(a + b) * k - d * e| ≤ 6 * M * R ^ 2 * r ^ 2 := by
  have hab : |a + b| ≤ M + M :=
    (abs_add_le a b).trans (add_le_add ha hb)
  have ht : 0 ≤ 2 * R * r := (abs_nonneg e).trans he
  calc
    |(a + b) * k - d * e|
        ≤ |(a + b) * k| + |d * e| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            (abs_add_le ((a + b) * k) (-(d * e)))
    _ = |a + b| * k + |d| * |e| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hk]
    _ ≤ (M + M) * k + (M * |e|) * |e| :=
          add_le_add (mul_le_mul_of_nonneg_right hab hk)
            (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    _ ≤ (M + M) * (r ^ 2 * R ^ 2) + (M * (2 * R * r)) * (2 * R * r) :=
          add_le_add (mul_le_mul_of_nonneg_left hk' (add_nonneg hM hM))
            (mul_le_mul (mul_le_mul_of_nonneg_left he hM) he
              (abs_nonneg _) (mul_nonneg hM ht))
    _ = 6 * M * R ^ 2 * r ^ 2 := by ring

private lemma radial_rpow_le {γ ε r : ℝ} (hg : γ ≤ 0) (hr : 0 < r)
    (he : 0 ≤ ε) :
    (r ^ 2 + ε) ^ (γ / 2) * r ^ 2 ≤ r ^ (γ + 2) := by
  calc
    (r ^ 2 + ε) ^ (γ / 2) * r ^ 2
        ≤ (r ^ 2) ^ (γ / 2) * r ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (le_add_of_nonneg_right he) (by linarith)
    _ = (r ^ (2 : ℝ)) ^ (γ / 2) * r ^ (2 : ℝ) := by
          rw [Real.rpow_two]
    _ = r ^ (γ + 2) := by
          rw [← Real.rpow_mul hr.le, show (2 : ℝ) * (γ / 2) = γ by ring,
            Real.rpow_add hr]

theorem pairQ_dominating {γ : ℝ} (hg : γ ≤ 0) {φ : ℝ → ℝ}
    (hp : ContDiff ℝ 2 φ) {R : ℝ} (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w : V, ‖v‖ ≤ R → ‖w‖ ≤ R → v ≠ w →
      ∀ ε : ℝ, 0 ≤ ε → |pairQ γ ε φ v w| ≤ C * ‖v-w‖^(γ+2) := by
  obtain ⟨M, hM, hbound⟩ := radial_second_bound hp R
  refine ⟨24 * M * R ^ 2, by positivity, ?_⟩
  intro v w hv hw hvw ε hε
  have hv' : ‖v‖ ^ 2 ∈ Icc (0 : ℝ) (R ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg v) hv 2⟩
  have hw' : ‖w‖ ^ 2 ∈ Icc (0 : ℝ) (R ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg w) hw 2⟩
  have hd := radial_deriv_lipschitz hp hbound hv' hw'
  have hbr := radial_bracket_le hM.le (hbound _ hv') (hbound _ hw') hd
    (radial_sq_sub_le hv hw) (sq_nonneg ‖cross v w‖)
    (radial_cross_sq_le v w hw)
  have hdist : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
  have hfac : 0 ≤ 4 * (‖v - w‖ ^ 2 + ε) ^ (γ / 2) := by positivity
  unfold pairQ
  rw [abs_mul, abs_of_nonneg hfac]
  calc
    _ ≤ 4 * (‖v - w‖ ^ 2 + ε) ^ (γ / 2) *
          (6 * M * R ^ 2 * ‖v - w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbr hfac
    _ = 24 * M * R ^ 2 *
          ((‖v - w‖ ^ 2 + ε) ^ (γ / 2) * ‖v - w‖ ^ 2) := by ring
    _ ≤ 24 * M * R ^ 2 * ‖v - w‖ ^ (γ + 2) :=
        mul_le_mul_of_nonneg_left (radial_rpow_le hg hdist hε) (by positivity)

end Landau
