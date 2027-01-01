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

private def CoreLaw {R : Type*} [Add R] (p m a b : R) : Prop :=
  p + m = (a + b) + (a + b)

private lemma core_sum {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    {p m a b : ι → R} (h : ∀ i, CoreLaw (p i) (m i) (a i) (b i)) :
    CoreLaw (∑ i, p i) (∑ i, m i) (∑ i, a i) (∑ i, b i) := by
  unfold CoreLaw at h ⊢
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

private lemma core_mul {w p m a b : ℝ≥0∞} (h : CoreLaw p m a b) :
    CoreLaw (w * p) (w * m) (w * a) (w * b) := by
  unfold CoreLaw at h ⊢
  simpa only [mul_add] using congrArg (fun z : ℝ≥0∞ => w * z) h

private lemma core_ofReal {p m a b : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : CoreLaw p m a b) :
    CoreLaw (ENNReal.ofReal p) (ENNReal.ofReal m)
      (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  unfold CoreLaw at h ⊢
  rw [← ENNReal.ofReal_add hp hm, ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_add (add_nonneg ha hb) (add_nonneg ha hb), h]

private lemma core_lintegral {p m a b : Gas n → ℝ≥0∞}
    (hp : Measurable p) (ha : Measurable a) (hb : Measurable b)
    (h : ∀ x, CoreLaw (p x) (m x) (a x) (b x)) :
    CoreLaw (∫⁻ x, p x ∂πN n) (∫⁻ x, m x ∂πN n)
      (∫⁻ x, a x ∂πN n) (∫⁻ x, b x ∂πN n) := by
  unfold CoreLaw at h ⊢
  have hab : Measurable (fun x => a x + b x) := ha.add hb
  rw [← lintegral_add_left hp, ← lintegral_add_left ha,
    ← lintegral_add_left hab]
  exact lintegral_congr h

private lemma core_join {p m a b p' m' a' b' : ℝ≥0∞}
    (h : CoreLaw p m a b) (h' : CoreLaw p' m' a' b') :
    (p + p') + (m + m') = 2 * (a + a') + 2 * (b + b') := by
  unfold CoreLaw at h h'
  rw [add_add_add_comm, h, h', two_mul, two_mul]
  ac_rfl

private lemma core_norm_para (u v : V) :
    CoreLaw (‖u + v‖ ^ 2) (‖u - v‖ ^ 2) (‖u‖ ^ 2) (‖v‖ ^ 2) := by
  unfold CoreLaw
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

private lemma core_fd_add {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Gas n) :
    fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x := by
  have h : HasFDerivAt (f + g) (fderiv ℝ f x + fderiv ℝ g x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.add
      (hg.differentiable (by simp) x).hasFDerivAt
  exact h.fderiv

private lemma core_fd_sub {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Gas n) :
    fderiv ℝ (f - g) x = fderiv ℝ f x - fderiv ℝ g x := by
  have h : HasFDerivAt (f - g) (fderiv ℝ f x - fderiv ℝ g x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.sub
      (hg.differentiable (by simp) x).hasFDerivAt
  exact h.fderiv

private lemma core_rotation_add {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Idx n) (x : Gas n) :
    rotation (f + g) i j x = rotation f i j x + rotation g i j x := by
  ext k
  change rotation (f + g) i j x k = rotation f i j x k + rotation g i j x k
  rw [← rotation_speed i j k x (f + g), ← rotation_speed i j k x f,
    ← rotation_speed i j k x g, core_fd_add hf hg] <;> rfl

private lemma core_rotation_sub {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Idx n) (x : Gas n) :
    rotation (f - g) i j x = rotation f i j x - rotation g i j x := by
  ext k
  change rotation (f - g) i j x k = rotation f i j x k - rotation g i j x k
  rw [← rotation_speed i j k x (f - g), ← rotation_speed i j k x f,
    ← rotation_speed i j k x g, core_fd_sub hf hg] <;> rfl

private lemma core_grad_add {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Gas n) :
    grad (f + g) x = grad f x + grad g x := by
  unfold grad
  rw [core_fd_add hf hg] <;> rfl

private lemma core_grad_sub {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Gas n) :
    grad (f - g) x = grad f x - grad g x := by
  unfold grad
  rw [core_fd_sub hf hg] <;> rfl

private lemma core_sphere_add {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Gas n) :
    sphereGrad (f + g) x = sphereGrad f x + sphereGrad g x := by
  unfold sphereGrad
  rw [core_grad_add hf hg]
  funext i
  simp only [tangentPart, center, Pi.add_apply, inner_add_right,
    Finset.sum_add_distrib, smul_add, add_div, add_smul]
  abel

private lemma core_sphere_sub {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Gas n) :
    sphereGrad (f - g) x = sphereGrad f x - sphereGrad g x := by
  unfold sphereGrad
  rw [core_grad_sub hf hg]
  funext i
  simp only [tangentPart, center, Pi.sub_apply, inner_sub_right,
    Finset.sum_sub_distrib, smul_sub, sub_div, sub_smul]
  abel

private lemma core_angular_meas (γ ε : ℝ) {f : Field n}
    (hf : ContDiff ℝ ∞ f) (i j : Idx n) :
    Measurable (fun x : Gas n =>
      (ENNReal.ofReal (‖x i - x j‖ ^ 2 + ε)) ^ (γ / 2) *
        ENNReal.ofReal (‖rotation f i j x‖ ^ 2)) := by
  have hbase : Continuous (fun x : Gas n => ‖x i - x j‖ ^ 2 + ε) := by
    fun_prop
  have hpow : Continuous (fun t : ℝ≥0∞ => t ^ (γ / 2)) := by
    apply ENNReal.continuous_rpow_const
  have hsq : Continuous (fun z : V => ‖z‖ ^ 2) := by
    fun_prop
  have hr : Continuous (fun x => ‖rotation f i j x‖ ^ 2) :=
    hsq.comp (rotation_cont hf i j)
  exact (hpow.comp (ENNReal.continuous_ofReal.comp hbase)).measurable.mul
    (ENNReal.continuous_ofReal.comp hr).measurable

private lemma core_regular_para (γ ε : ℝ) {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    CoreLaw (regularCost γ ε (rotation (f + g)))
      (regularCost γ ε (rotation (f - g)))
      (regularCost γ ε (rotation f)) (regularCost γ ε (rotation g)) := by
  have hfg : ContDiff ℝ ∞ (f + g) := hf.add hg
  unfold regularCost
  apply core_mul
  apply core_sum
  intro i
  apply core_sum
  intro j
  refine core_lintegral (core_angular_meas γ ε hfg i j)
    (core_angular_meas γ ε hf i j) (core_angular_meas γ ε hg i j) ?_
  intro x
  apply core_mul
  refine core_ofReal (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ?_
  rw [core_rotation_add hf hg, core_rotation_sub hf hg]
  exact core_norm_para _ _

private lemma core_grad_cont {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Continuous (grad f) := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  let e : V ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  apply continuous_pi
  intro i
  have hc : Continuous (fun x : Gas n => fun k : Fin 3 =>
      fderiv ℝ f x (Pi.single i (EuclideanSpace.single k 1))) := by
    apply continuous_pi
    intro k
    exact hd.clm_apply continuous_const
  exact e.symm.continuous.comp hc

set_option maxHeartbeats 800000 in
private lemma core_sphere_meas {f : Field n} (hf : ContDiff ℝ ∞ f) :
    Measurable (fun x => ENNReal.ofReal (energy (sphereGrad f x))) := by
  have hcenter : ∀ i : Idx n, Continuous (fun w : Gas n => center w i) := by
    intro i
    unfold center
    fun_prop
  have hcoeff : Continuous (fun p : Gas n × Gas n =>
      (∑ r, inner ℝ (p.1 r) (p.2 r)) / (3 * Count n)) := by
    simp only [div_eq_mul_inv]
    fun_prop
  have ht : Continuous (fun p : Gas n × Gas n =>
      tangentPart p.1 p.2) := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun p : Gas n × Gas n => p.1 i) := by
      fun_prop
    have hw : Continuous (fun p : Gas n × Gas n => center p.2 i) :=
      (hcenter i).comp continuous_snd
    exact hw.sub (hcoeff.smul hi)
  have he : Continuous (fun w : Gas n => energy w) := by
    unfold energy
    fun_prop
  have hc : Continuous (fun x : Gas n => energy (sphereGrad f x)) :=
    he.comp (ht.comp (continuous_id.prodMk (core_grad_cont hf)))
  exact (ENNReal.continuous_ofReal.comp hc).measurable

private lemma core_energy_nonneg (w : Gas n) : 0 ≤ energy w := by
  unfold energy
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma core_energy_para (u v : Gas n) :
    CoreLaw (energy (u + v)) (energy (u - v)) (energy u) (energy v) := by
  unfold energy
  apply core_sum
  intro i
  exact core_norm_para (u i) (v i)

private lemma core_sphere_para {f g : Field n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    CoreLaw
      (∫⁻ x, ENNReal.ofReal (energy (sphereGrad (f + g) x)) ∂πN n)
      (∫⁻ x, ENNReal.ofReal (energy (sphereGrad (f - g) x)) ∂πN n)
      (∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n)
      (∫⁻ x, ENNReal.ofReal (energy (sphereGrad g x)) ∂πN n) := by
  have hfg : ContDiff ℝ ∞ (f + g) := hf.add hg
  refine core_lintegral (core_sphere_meas hfg)
    (core_sphere_meas hf) (core_sphere_meas hg) ?_
  intro x
  refine core_ofReal (core_energy_nonneg _) (core_energy_nonneg _)
    (core_energy_nonneg _) (core_energy_nonneg _) ?_
  rw [core_sphere_add hf hg, core_sphere_sub hf hg]
  exact core_energy_para _ _

theorem core_para (γ ε δ : ℝ) (f g : Field n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ellipticCore γ ε δ (f+g) + ellipticCore γ ε δ (f-g) =
      2 * ellipticCore γ ε δ f + 2 * ellipticCore γ ε δ g := by
  unfold ellipticCore
  exact core_join
    (core_mul (core_regular_para γ ε hf hg))
    (core_mul (core_sphere_para hf hg))

end ClosureForm

end Landau
