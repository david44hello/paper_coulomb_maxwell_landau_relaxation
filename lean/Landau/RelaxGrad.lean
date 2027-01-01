-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma relax_slope {T : ℝ → ℝ} (hT : LipschitzWith 1 T) (s : ℝ) :
    |deriv T s| ≤ 1 := by
  have hb := norm_deriv_le_of_lipschitz (x₀ := s) hT
  simpa only [Real.norm_eq_abs, NNReal.coe_one] using hb

private lemma relax_grad {f : Field n} (hf : ContDiff ℝ ∞ f)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) (x : Gas n) :
    grad (T ∘ f) x = deriv T (f x) • grad f x := by
  have hd : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  have hs : DifferentiableAt ℝ T (f x) := (ht.differentiable (by simp)) (f x)
  have hder : fderiv ℝ (T ∘ f) x = deriv T (f x) • fderiv ℝ f x :=
    (HasDerivAt.comp_hasFDerivAt x hs.hasDerivAt hd.hasFDerivAt).fderiv
  funext i
  apply PiLp.ext
  intro k
  exact DFunLike.congr_fun hder (Pi.single i (EuclideanSpace.single k 1))

private lemma relax_cross (v w : V) (a : ℝ) :
    cross v (a • w) = a • cross v w := by
  have hl : v.ofLp ⨯₃ (a • w.ofLp) = a • (v.ofLp ⨯₃ w.ofLp) :=
    LinearMap.map_smul _ _ _
  have hc := congrArg (fun u : Fin 3 → ℝ => (WithLp.toLp 2 u : V)) hl
  exact hc

private lemma relax_rotation {f : Field n} (hf : ContDiff ℝ ∞ f)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) (i j : Idx n) (x : Gas n) :
    rotation (T ∘ f) i j x = deriv T (f x) • rotation f i j x := by
  have hi : grad (T ∘ f) x i = deriv T (f x) • grad f x i :=
    congrFun (relax_grad hf ht x) i
  have hj : grad (T ∘ f) x j = deriv T (f x) • grad f x j :=
    congrFun (relax_grad hf ht x) j
  change cross (x i - x j) (grad (T ∘ f) x i - grad (T ∘ f) x j) =
    deriv T (f x) • cross (x i - x j) (grad f x i - grad f x j)
  rw [hi, hj, ← smul_sub, relax_cross]

private lemma relax_combine (a c s d : ℝ) (u v z : V) :
    (a • u - c • (a • v)) - ((a * s) / d) • z =
      a • ((u - c • v) - (s / d) • z) := by
  first
    | module
    | rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, mul_div_assoc,
        mul_comm c a]

private lemma relax_tangent (x w : Gas n) (a : ℝ) :
    tangentPart x (a • w) = a • tangentPart x w := by
  funext i
  have hsum : (∑ j, a • w j) = a • ∑ j, w j := by
    rw [Finset.smul_sum]
  have hinner : (∑ r, inner ℝ (x r) (a • w r)) = a * ∑ r, inner ℝ (x r) (w r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => real_inner_smul_right _ _ _
  change (a • w i - (Count n)⁻¹ • ∑ j, a • w j) -
      ((∑ r, inner ℝ (x r) (a • w r)) / (3 * Count n)) • x i =
    a • ((w i - (Count n)⁻¹ • ∑ j, w j) -
      ((∑ r, inner ℝ (x r) (w r)) / (3 * Count n)) • x i)
  rw [hsum, hinner]
  exact relax_combine _ _ _ _ _ _ _

private lemma relax_sphere {f : Field n} (hf : ContDiff ℝ ∞ f)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) (x : Gas n) :
    sphereGrad (T ∘ f) x = deriv T (f x) • sphereGrad f x := by
  change tangentPart x (grad (T ∘ f) x) = deriv T (f x) • tangentPart x (grad f x)
  rw [relax_grad hf ht x, relax_tangent]

private lemma relax_norm {a : ℝ} (ha : |a| ≤ 1) (v : V) :
    ‖a • v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hs : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).mpr ha
  have he : ‖a • v‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [he]
  exact mul_le_of_le_one_left (sq_nonneg _) hs

private lemma relax_energy {a : ℝ} (ha : |a| ≤ 1) (w : Gas n) :
    energy (a • w) ≤ energy w := by
  change (∑ i, ‖a • w i‖ ^ 2) ≤ ∑ i, ‖w i‖ ^ 2
  exact Finset.sum_le_sum fun i _ => relax_norm ha (w i)

private lemma relax_cost {γ ε : ℝ} {f : Field n} (hf : ContDiff ℝ ∞ f)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) (hT : LipschitzWith 1 T) :
    regularCost γ ε (rotation (T ∘ f)) ≤ regularCost γ ε (rotation f) := by
  have hr : ∀ (i j : Idx n) (x : Gas n),
      ENNReal.ofReal (‖rotation (T ∘ f) i j x‖ ^ 2) ≤
        ENNReal.ofReal (‖rotation f i j x‖ ^ 2) := by
    intro i j x
    rw [relax_rotation hf ht i j x]
    exact ENNReal.ofReal_le_ofReal (relax_norm (relax_slope hT (f x)) _)
  unfold regularCost
  refine mul_le_mul' le_rfl ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact lintegral_mono fun x => mul_le_mul' le_rfl (hr i j x)

private lemma relax_diffusion {f : Field n} (hf : ContDiff ℝ ∞ f)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) (hT : LipschitzWith 1 T) :
    (∫⁻ x, ENNReal.ofReal (energy (sphereGrad (T ∘ f) x)) ∂πN n) ≤
      ∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n := by
  have hr : ∀ x : Gas n,
      ENNReal.ofReal (energy (sphereGrad (T ∘ f) x)) ≤
        ENNReal.ofReal (energy (sphereGrad f x)) := by
    intro x
    rw [relax_sphere hf ht x]
    exact ENNReal.ofReal_le_ofReal (relax_energy (relax_slope hT (f x)) _)
  exact lintegral_mono fun x => hr x

theorem core_contraction {γ ε δ : ℝ} {f : Field n} (hf : ContDiff ℝ ∞ f)
    (T : ℝ → ℝ) (ht : ContDiff ℝ ∞ T) (hT : LipschitzWith 1 T) :
    ellipticCore γ ε δ (T ∘ f) ≤ ellipticCore γ ε δ f := by
  unfold ellipticCore
  exact add_le_add (mul_le_mul' le_rfl (relax_cost hf ht hT))
    (mul_le_mul' le_rfl (relax_diffusion hf ht hT))

end ClosureForm

end Landau
