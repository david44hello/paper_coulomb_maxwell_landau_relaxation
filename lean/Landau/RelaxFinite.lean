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

private lemma core_lintegral_finite {u : Gas n → ℝ}
    (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ u x) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂πN n) ≠ ⊤ := by
  have hi : Integrable u (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hu 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu₀)]
  exact ENNReal.ofReal_ne_top

private lemma core_grad_continuous {f : Field n}
    (hf : ContDiff ℝ ∞ f) (i : Idx n) :
    Continuous (fun x => grad f x i) := by
  let e : V ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hd : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp)
  have hc : Continuous (fun (x : Gas n) (k : Fin 3) =>
      fderiv ℝ f x (Pi.single i (EuclideanSpace.single k 1))) := by
    apply continuous_pi
    intro k
    exact hd.clm_apply continuous_const
  exact e.symm.continuous.comp hc

private lemma core_sphere_energy_continuous {f : Field n}
    (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => energy (sphereGrad f x)) := by
  have hx : ∀ i : Idx n, Continuous (fun x : Gas n => x i) := by
    intro i
    exact continuous_apply i
  have hg : ∀ i : Idx n, Continuous (fun x => grad f x i) :=
    fun i => core_grad_continuous hf i
  have hs : Continuous (fun x => ∑ j, grad f x j) := by
    apply continuous_finsetSum
    intro j _
    exact hg j
  have hconst : Continuous (fun _ : Gas n => (Count n)⁻¹) :=
    continuous_const
  have hc : ∀ i : Idx n, Continuous (fun x => center (grad f x) i) := by
    intro i
    unfold center
    exact (hg i).sub (hconst.smul hs)
  have hd : Continuous (fun x : Gas n =>
      ∑ r, inner ℝ (x r) (grad f x r)) := by
    apply continuous_finsetSum
    intro r _
    exact (hx r).inner (hg r)
  have ht : ∀ i : Idx n, Continuous (fun x => sphereGrad f x i) := by
    intro i
    unfold sphereGrad tangentPart
    exact (hc i).sub ((hd.div_const (3 * Count n)).smul (hx i))
  unfold energy
  apply continuous_finsetSum
  intro i _
  exact (ht i).norm.pow 2

private lemma core_sphere_finite {f : Field n}
    (hf : ContDiff ℝ ∞ f) :
    (∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n) ≠ ⊤ := by
  apply core_lintegral_finite (core_sphere_energy_continuous hf)
  intro x
  unfold energy
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma core_pair_finite (p : ℝ) {u : Gas n → ℝ}
    (hu : Continuous u) (hu₀ : ∀ x, 0 < u x)
    {v : Gas n → V} (hv : Continuous v) :
    (∫⁻ x, (ENNReal.ofReal (u x)) ^ p *
      ENNReal.ofReal (‖v x‖ ^ 2) ∂πN n) ≠ ⊤ := by
  have hp : Continuous (fun x => u x ^ p) :=
    hu.rpow_const (fun x => Or.inl (hu₀ x).ne')
  have heq :
      (fun x => (ENNReal.ofReal (u x)) ^ p *
        ENNReal.ofReal (‖v x‖ ^ 2)) =
      (fun x => ENNReal.ofReal (u x ^ p * ‖v x‖ ^ 2)) := by
    funext x
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hu₀ x).le p),
      ENNReal.ofReal_rpow_of_pos (hu₀ x)]
  rw [heq]
  exact core_lintegral_finite (hp.mul (hv.norm.pow 2))
    (fun x => mul_nonneg (Real.rpow_nonneg (hu₀ x).le p) (sq_nonneg _))

private lemma core_regular_cost_finite (γ : ℝ) {ε : ℝ}
    (he : 0 < ε) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    regularCost γ ε (rotation f) ≠ ⊤ := by
  unfold regularCost
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  refine ENNReal.sum_ne_top.mpr ?_
  intro i _
  refine ENNReal.sum_ne_top.mpr ?_
  intro j _
  refine core_pair_finite (γ / 2)
    (u := fun x : Gas n => ‖x i - x j‖ ^ 2 + ε)
    ?_ ?_ (rotation_cont hf i j)
  · fun_prop
  · intro x
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) he

theorem core_finite (γ δ : ℝ) {ε : ℝ} (he : 0 < ε) {f : Field n}
    (hf : ContDiff ℝ ∞ f) : ellipticCore γ ε δ f ≠ ⊤ := by
  unfold ellipticCore
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (core_regular_cost_finite γ he hf),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (core_sphere_finite hf)⟩

end ClosureForm

end Landau
