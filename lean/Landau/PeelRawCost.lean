-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.NormalDensity
public import Landau.FluxMeas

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

private lemma raw_cross_smul (a b : V) (c : ℝ) :
    cross a (c • b) = c • cross a b := by
  change WithLp.toLp 2 (a.ofLp ⨯₃ (c • b.ofLp)) =
    WithLp.toLp 2 (c • (a.ofLp ⨯₃ b.ofLp))
  rw [map_smul]

private lemma raw_rotation_scale (hu : ContDiff ℝ ∞ u) (c : ℝ)
    (i j : Idx n) (x : Gas n) :
    rotation (fun y => c * u y) i j x = c • rotation u i j x := by
  have hd : fderiv ℝ (fun y => c * u y) x = c • fderiv ℝ u x := by
    exact (((hu.differentiable (by simp)) x).hasFDerivAt.const_smul c).fderiv
  have hg (l : Idx n) :
      grad (fun y => c * u y) x l = c • grad u x l := by
    unfold grad
    rw [hd] <;> rfl
  unfold rotation
  rw [hg i, hg j, ← smul_sub, raw_cross_smul]

private lemma raw_sqCost_scale (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    sqCost (fun y => c * u y) = c ^ 2 * sqCost u := by
  unfold sqCost
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold dirichlet
  simp only [raw_rotation_scale hu, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]

private lemma raw_sqCost_sum (u : Field n) (hu : ContDiff ℝ ∞ u) :
    ENNReal.ofReal (sqCost u) =
      ∑ i, ∑ j, ∫⁻ x, ENNReal.ofReal (‖rotation u i j x‖ ^ 2) ∂πN n := by
  let g (p : Idx n × Idx n) (x : Gas n) := ‖rotation u p.1 p.2 x‖ ^ 2
  have hint (p : Idx n × Idx n) : Integrable (g p) (πN n) := by
    have hc : Continuous (g p) := (rotation_cont hu p.1 p.2).norm.pow 2
    exact memLp_one_iff_integrable.mp (shell_bounded hc 1)
  have hn (p : Idx n × Idx n) (x : Gas n) : 0 ≤ g p x :=
    sq_nonneg _
  have he (p : Idx n × Idx n) :
      ENNReal.ofReal (∫ x, g p x ∂πN n) =
        ∫⁻ x, ENNReal.ofReal (g p x) ∂πN n := by
    exact ofReal_integral_eq_lintegral_ofReal (hint p)
      (Eventually.of_forall (hn p))
  have hsum : sqCost u = ∑ p, ∫ x, g p x ∂πN n := by
    unfold sqCost dirichlet
    rw [← integral_finsetSum]
    · simp only [Fintype.sum_prod_type, g]
    · intro p _
      exact hint p
  rw [hsum, ENNReal.ofReal_sum_of_nonneg]
  · simp_rw [he]
    simp only [Fintype.sum_prod_type, g]
  · intro p _
    exact integral_nonneg (hn p)

theorem sq_cost_factor (u : Field n) (hu : ContDiff ℝ ∞ u)
    {m : ℝ} (hm : 0 < m) :
    let w : Field n := fun y => (√m)⁻¹ * u y
    0 ≤ sqCost u ∧ cost 0 (rotation w) =
      ENNReal.ofReal (2 / (Count n * (Count n - 1)) * sqCost u / m) := by
  intro w
  constructor
  · unfold sqCost dirichlet
    apply integral_nonneg
    intro x
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  · have hw : ContDiff ℝ ∞ w := contDiff_const.mul hu
    have hscale : sqCost w = m⁻¹ * sqCost u := by
      change sqCost (fun y => (√m)⁻¹ * u y) = _
      rw [raw_sqCost_scale hu, inv_pow, Real.sq_sqrt hm.le]
    have hn : 0 < Count n - 1 := by
      unfold Count
      push_cast
      have h : (0 : ℝ) ≤ n := by positivity
      linarith
    have hn' : 0 < Count n := by linarith
    have hc : 0 ≤ 2 / (Count n * (Count n - 1)) :=
      div_nonneg (by norm_num) (mul_nonneg hn'.le hn.le)
    unfold cost
    simp only [pairWeight, zero_div, ENNReal.rpow_zero, one_mul]
    rw [← raw_sqCost_sum w hw, hscale, ← ENNReal.ofReal_mul hc]
    congr 1
    ring

end Peel

end Landau
