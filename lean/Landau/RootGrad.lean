-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Normalize
public import Landau.GasReference
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma root_deriv_bound (t : ℝ) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => √((s ^ 2 + ε) / c)) d t ∧
      d ^ 2 ≤ c⁻¹ := by
  have hp : 0 < (t ^ 2 + ε) / c :=
    div_pos (add_pos_of_nonneg_of_pos (sq_nonneg t) he) hc
  have hs : 0 < √((t ^ 2 + ε) / c) := Real.sqrt_pos.mpr hp
  refine ⟨t / (c * √((t ^ 2 + ε) / c)), ?_, ?_⟩
  · have hid := hasDerivAt_id' t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have hm : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
        hid.mul hid
      simpa only [pow_two, two_mul, one_mul, mul_one] using hm
    convert ((hsq.add_const ε).div_const c).sqrt hp.ne' using 1 <;>
      field_simp <;> ring
  · rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
    have hden : 0 < c ^ 2 * ((t ^ 2 + ε) / c) :=
      mul_pos (pow_pos hc 2) hp
    apply (div_le_iff₀ hden).2
    calc
      t ^ 2 ≤ t ^ 2 + ε := le_add_of_nonneg_right he.le
      _ = c⁻¹ * (c ^ 2 * ((t ^ 2 + ε) / c)) := by
        field_simp <;> ring

private lemma grad_comp_scalar {n : ℕ} {f : Field n} {g : ℝ → ℝ}
    {x : Gas n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g d (f x)) (i : Idx n) :
    grad (g ∘ f) x i = d • grad f x i := by
  have hchain := hg.hasFDerivAt.comp x hf.hasFDerivAt
  ext k
  let v : Gas n := Pi.single i (EuclideanSpace.single k 1)
  change fderiv ℝ (g ∘ f) x v = d * fderiv ℝ f x v
  rw [hchain.fderiv]
  exact mul_comm (fderiv ℝ f x v) d

private lemma cross_smul_right (v w : V) (a : ℝ) :
    cross v (a • w) = a • cross v w := by
  change WithLp.toLp 2 (v.ofLp ⨯₃ (a • w.ofLp)) =
    WithLp.toLp 2 (a • (v.ofLp ⨯₃ w.ofLp))
  rw [map_smul]

private lemma rotation_comp_scalar {n : ℕ} {f : Field n} {g : ℝ → ℝ}
    {x : Gas n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g d (f x)) (i j : Idx n) :
    rotation (g ∘ f) i j x = d • rotation f i j x := by
  unfold rotation
  rw [grad_comp_scalar hf hg i, grad_comp_scalar hf hg j,
    ← smul_sub, cross_smul_right]

private lemma cost_zero_le {n : ℕ} {G g : Flux n} {a : ℝ}
    (ha : 0 ≤ a)
    (hbound : ∀ (i j : Idx n) (x : Gas n),
      ‖G i j x‖ ^ 2 ≤ a * ‖g i j x‖ ^ 2) :
    cost 0 G ≤ ENNReal.ofReal a * cost 0 g := by
  unfold cost
  rw [mul_left_comm (ENNReal.ofReal a)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [pairWeight, zero_div, ENNReal.rpow_zero, one_mul]
  rw [← lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (hbound i j x)

theorem root_regular {n : ℕ} {f : Field n} (hf : ContDiff ℝ ∞ f) {ε : ℝ}
    (he : 0 < ε) (hc : 0 < normalizer f ε) :
    ContDiff ℝ ∞ (fun x => √(regularDensity f ε x)) ∧
    (∀ x, 0 < √(regularDensity f ε x)) ∧
    cost 0 (rotation (fun x => √(regularDensity f ε x))) ≤
      ENNReal.ofReal ((normalizer f ε)⁻¹) * cost 0 (rotation f) := by
  have hp : ∀ x, 0 < regularDensity f ε x := by
    intro x
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg (f x)) he) hc
  have hsm : ContDiff ℝ ∞ (regularDensity f ε) := by
    change ContDiff ℝ ∞ (fun x => (f x ^ 2 + ε) / normalizer f ε)
    simp only [pow_two, div_eq_mul_inv]
    exact ((hf.mul hf).add contDiff_const).mul contDiff_const
  refine ⟨hsm.sqrt (fun x => (hp x).ne'), fun x => Real.sqrt_pos.mpr (hp x), ?_⟩
  refine cost_zero_le (inv_nonneg.mpr hc.le) ?_
  intro i j x
  let g : ℝ → ℝ := fun t => √((t ^ 2 + ε) / normalizer f ε)
  obtain ⟨d, hd, hbound⟩ := root_deriv_bound (f x) he hc
  change HasDerivAt g d (f x) at hd
  have hfx : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  change ‖rotation (g ∘ f) i j x‖ ^ 2 ≤
    (normalizer f ε)⁻¹ * ‖rotation f i j x‖ ^ 2
  rw [rotation_comp_scalar hfx hd i j, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

end Landau
