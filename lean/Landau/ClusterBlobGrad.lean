-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.MarkFlux

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma blob_line_speed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)

private lemma blob_norm_sq_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => ‖x + t • y‖ ^ 2)
      (2 * inner ℝ x y) 0 := by
  have hpoly (t : ℝ) :
      ‖x + t • y‖ ^ 2 =
        ‖x‖ ^ 2 + t * (2 * inner ℝ x y) + (t * t) * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hadd (f g : ℝ → ℝ) : f + g = fun t => f t + g t := by
    funext t
    rw [Pi.add_apply]
  have hmul (f g : ℝ → ℝ) : f * g = fun t => f t * g t := by
    funext t
    rw [Pi.mul_apply]
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' _
  simpa only [hpoly, hadd, hmul, one_mul, mul_zero, zero_mul, add_zero, zero_add] using
    (((ht.mul_const (2 * inner ℝ x y)).const_add (‖x‖ ^ 2)).add
      ((ht.mul ht).mul_const (‖y‖ ^ 2)))

private lemma blob_cutoff_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ) (x y : E) :
    |deriv ψ (‖x‖ ^ 2 / r ^ 2) * (2 * inner ℝ x y / r ^ 2)| ≤
      8 / r * ‖y‖ := by
  by_cases hx : ‖x‖ ≤ 2 * r
  · have hs : |deriv ψ (‖x‖ ^ 2 / r ^ 2)| ≤ 2 := by
      simpa using hc.slope (‖x‖ ^ 2 / r ^ 2)
    have hi : |inner ℝ x y| ≤ 2 * r * ‖y‖ :=
      (abs_real_inner_le_norm x y).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg y))
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_pos (pow_pos hr 2)]
    calc
      _ ≤ 2 * (2 * (2 * r * ‖y‖) / r ^ 2) := by
        exact mul_le_mul hs
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hi (by norm_num)) (sq_nonneg r))
          (by positivity) (by norm_num)
      _ = 8 / r * ‖y‖ := by
        field_simp <;> ring
  · have hlarge : 2 * (1 : ℝ) ≤ ‖x‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (pow_pos hr 2)]
      have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * r by positivity)
        (not_le.mp hx).le 2
      nlinarith [sq_nonneg r]
    have hz := hc.zero (‖x‖ ^ 2 / r ^ 2) hlarge
    have hmin : IsLocalMin ψ (‖x‖ ^ 2 / r ^ 2) := by
      exact Filter.Eventually.of_forall fun z =>
        hz.le.trans (hc.between z).1
    rw [hmin.deriv_eq_zero, zero_mul, abs_zero]
    positivity

private lemma blob_cutoff_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ) (x y : E) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => ψ (‖x + t • y‖ ^ 2 / r ^ 2)) d 0 ∧
      |d| ≤ 8 / r * ‖y‖ := by
  have hψ : Differentiable ℝ ψ := hc.smooth.differentiable (by simp)
  have hq := (blob_norm_sq_line x y).div_const (r ^ 2)
  refine ⟨deriv ψ (‖x‖ ^ 2 / r ^ 2) * (2 * inner ℝ x y / r ^ 2),
    ?_, blob_cutoff_bound hr hc x y⟩
  simpa only [Function.comp_def, zero_smul, add_zero] using
    ((hψ (‖x + (0 : ℝ) • y‖ ^ 2 / r ^ 2)).hasDerivAt.comp
      (0 : ℝ) hq)

theorem blob_slope (h : Regime R δ a) {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ)
    (v w : V) : |fderiv ℝ (blob ψ R δ a) v w| ≤ 32/(a*δ)*‖w‖ := by
  have hδ : 0 < δ := h.thin
  have hR : 0 < R := by linarith [h.large]
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hR hδ) h.scale
  have had : 0 < a * δ := mul_pos ha hδ
  have had' : a * δ ≤ δ :=
    mul_le_of_le_one_left hδ.le (by linarith [h.aspect])
  have hdiv : 8 / δ ≤ 8 / (a * δ) :=
    div_le_div_of_nonneg_left (by norm_num) had had'
  have hw : ‖w 0‖ ≤ ‖w‖ := by
    apply PiLp.norm_apply_le
  by_cases hd : DifferentiableAt ℝ (blob ψ R δ a) v
  · obtain ⟨d₁, hd₁, hb₁⟩ := blob_cutoff_line hδ hc (v - pole R) w
    obtain ⟨d₂, hd₂, hb₂⟩ := blob_cutoff_line had hc (v 0 - R) (w 0)
    have h₁ : HasDerivAt
        (fun t : ℝ => ψ (‖v + t • w - pole R‖ ^ 2 / δ ^ 2)) d₁ 0 := by
      have he (t : ℝ) : v + t • w - pole R = v - pole R + t • w := by
        abel
      simpa only [he] using hd₁
    have h₂ : HasDerivAt
        (fun t : ℝ => ψ (((v + t • w) 0 - R) ^ 2 / (a * δ) ^ 2)) d₂ 0 := by
      have he (t : ℝ) : (v + t • w) 0 - R = v 0 - R + t • w 0 := by
        change v 0 + t • w 0 - R = v 0 - R + t • w 0
        abel
      simpa only [he, Real.norm_eq_abs, sq_abs] using hd₂
    have hfd : HasFDerivAt (blob ψ R δ a)
        (fderiv ℝ (blob ψ R δ a) v) (v + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hblob : HasDerivAt (fun t : ℝ => blob ψ R δ a (v + t • w))
        (fderiv ℝ (blob ψ R δ a) v w) 0 := by
      exact hfd.comp_hasDerivAt (0 : ℝ) (blob_line_speed v w)
    have hψ (s : ℝ) : |ψ s| ≤ 1 := by
      rw [abs_of_nonneg (hc.between s).1]
      exact (hc.between s).2
    rw [hblob.unique (h₁.mul h₂)]
    calc
      _ ≤ |d₁| + |d₂| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hψ _)
        · rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ _)
      _ ≤ 8 / (a * δ) * ‖w‖ + 8 / (a * δ) * ‖w‖ := by
        exact add_le_add
          (hb₁.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg w)))
          (hb₂.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
      _ ≤ 32 / (a * δ) * ‖w‖ := by
        rw [← add_mul, ← add_div]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) had.le) (norm_nonneg w)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    have hz : (0 : V →L[ℝ] ℝ) w = 0 := by
      first | rfl | simp
    rw [hz, abs_zero]
    positivity

end Cluster

end Landau
