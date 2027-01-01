-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterPacket
public import Landau.ClusterMixBasic
public import Landau.ClusterMixIntegral
public import Landau.ClusterMixCap

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

variable {f : V → ℝ}

theorem scaled_root_data (hu : ContDiff ℝ ∞ u) (hZ : 0 < normMass u) :
    ContDiff ℝ ∞ (scaleRoot u (normMass u)) ∧ normMass (scaleRoot u (normMass u)) = 1 := by
  refine ⟨contDiff_const.mul hu,?_⟩
  change (∫ x, ((√(normMass u))⁻¹ * u x)^2 ∂πN n) = 1
  simp_rw [mul_pow]
  rw [integral_const_mul,inv_pow,Real.sq_sqrt hZ.le]
  exact inv_mul_cancel₀ hZ.ne'

theorem scaled_test (u g : Field n) (hZ : 0 < Z) :
    shellTest (scaleRoot u Z) g = Z⁻¹ * shellTest u g := by
  unfold shellTest scaleRoot
  simp only [mul_pow,inv_pow,Real.sq_sqrt hZ.le,mul_assoc,integral_const_mul]

theorem scaled_cap (hf : Profile R δ a f) (hZ : exp (-Count n) ≤ Z) (x : Gas n) :
    scaleRoot (packet A f) Z x ^ 2 ≤ exp (Count n) := by
  have hb := (packet_bound hf A x).1
  have hpos := (exp_pos _).trans_le hZ
  rw [scaleRoot,mul_pow,inv_pow,Real.sq_sqrt hpos.le]
  apply (mul_le_of_le_one_right (inv_nonneg.mpr hpos.le) (by nlinarith [hb.1,hb.2] :
    packet A f x ^ 2 ≤ 1)).trans
  rw [Real.exp_neg] at hZ
  simpa using one_div_le_one_div_of_le (by positivity) hZ

theorem mix_data (hu : ContDiff ℝ ∞ u) (hm : normMass u = 1)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ContDiff ℝ ∞ (mix u p) ∧ (∀ x, 0 < mix u p x) ∧ Good (mix u p) := by
  haveI := gas_probability n
  obtain ⟨hs,hpos,hsym⟩ := mix_regular hu hp hp'
  have hmass := mix_integral hu p (measurable_const (a := (1:ℝ))) (integrable_const _) (by intros; rfl)
  simp only [shellTest,mul_one] at hmass
  change (∫ x, mix u p x ∂πN n) = (1-p) * (∫ _ : Gas n, (1:ℝ) ∂πN n) + p * normMass u at hmass
  refine ⟨hs,hpos,⟨hs.continuous.measurable,ae_of_all _ (fun x => (hpos x).le),?_⟩,hsym,?_⟩
  · rw [hmass,hm]; simp
  · exact memLp_one_iff_integrable.mp
      (shell_bounded (Real.continuous_mul_log.comp hs.continuous) 1)

theorem mix_entropy (hu : ContDiff ℝ ∞ u) (hm : normMass u = 1)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : ∀ x, u x ^ 2 ≤ exp (Count n)) :
    Capped (πN n) (mix u p) 1 ∧ h (πN n) (mix u p) ≤ 1 := by
  haveI := gas_probability n
  have hc : Capped (πN n) (mix u p) 1 := by
    unfold Capped
    rw [one_mul]
    exact mix_cap u hp hp' (Real.one_le_exp (by unfold Count; positivity)) (ae_of_all _ hb)
  exact ⟨hc,entropy_cap (mix_data hu hm hp hp').2.2.1 hc⟩

end Cluster

end Landau
