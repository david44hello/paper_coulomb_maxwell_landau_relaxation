-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelFrame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}

lemma used_meas (k : ℕ) (A : Finset (Idx n)) : Measurable (used k (A:=A)) := by
  unfold used observed
  fun_prop

lemma ref_meas (k : ℕ) (A : Finset (Idx n)) : Measurable (reference k (A:=A)) := by
  unfold reference logRef
  have h := used_meas k A
  apply Measurable.ite (measurableSet_lt h measurable_const)
  · fun_prop
  exact measurable_const

lemma reference_nonneg (k : ℕ) (a : Data A) : 0 ≤ reference k a := by
  unfold reference
  split <;> positivity

lemma observed_le (k : ℕ) (a : Data A) : observed a ≤ used k a :=
  le_add_of_nonneg_right (by unfold Count; positivity)

lemma ref_upper (r : Frame A k) (a : Data A) :
    reference k a ≤ exp (base (Count n) (Count k) (3 * A.card)) := by
  unfold reference
  split
  next h =>
    rw [Real.exp_le_exp, logRef]
    have hn : 0 < 3 * Count n := by unfold Count; positivity
    have hlow := sub_pos.mpr ((div_lt_one hn).mpr h)
    have hu : 1 - used k a / (3 * Count n) ≤ 1 :=
      sub_le_self _ (div_nonneg ((observed_nonneg a).trans (observed_le k a)) hn.le)
    have hk : 2 ≤ Count k := by unfold Count; norm_cast; omega
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by unfold dim; linarith [r.count]) (Real.log_nonpos hlow.le hu))
  next => positivity

theorem Polar.absolute (h : Polar r ν) : ν ≪ volume := by
  rw [h.law]
  exact withDensity_absolutelyContinuous _ _

theorem Polar.density (h : Polar r ν) {u : Data A → ℝ} (hi : Integrable u ν) :
    Integrable (fun a => reference k a * u a) volume ∧
    (∫ a, reference k a * u a) = ∫ a, u a ∂ν := by
  have hm := (ref_meas k A).ennreal_ofReal
  have ht : ∀ᵐ a : Data A ∂volume, ENNReal.ofReal (reference k a) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [h.law] at hi ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm ht] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (reference_nonneg k _), smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

end Peel

end Landau
