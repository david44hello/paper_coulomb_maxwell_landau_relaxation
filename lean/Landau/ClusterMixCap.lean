-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem mix_cap_at (u : Field n) {p M : ℝ} (hp : 0 < p) (hp' : p < 1) (hM : 1 ≤ M)
    (x : Gas n) (hx : ∀ e : Equiv.Perm (Idx n), u (x ∘ e)^2 ≤ M) :
    mix u p x ≤ M := by
  have hcard : 0 < (Fintype.card (Equiv.Perm (Idx n)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Idx n)))
  have havg : average u x ≤ M := by
    unfold average
    apply (div_le_iff₀ hcard).2
    calc
      (∑ e : Equiv.Perm (Idx n), (u (x ∘ e))^2)
          ≤ ∑ _e : Equiv.Perm (Idx n), M :=
        Finset.sum_le_sum (fun e _ => hx e)
      _ = M * (Fintype.card (Equiv.Perm (Idx n)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  unfold mix
  calc
    (1-p) + p * average u x ≤ (1-p) * M + p * M :=
      add_le_add (le_mul_of_one_le_right (sub_nonneg.mpr hp'.le) hM)
        (mul_le_mul_of_nonneg_left havg hp.le)
    _ = M := by ring

theorem mix_cap (u : Field n) {p M : ℝ} (hp : 0 < p) (hp' : p < 1) (hM : 1 ≤ M)
    (hb : ∀ᵐ x ∂πN n, u x ^ 2 ≤ M) :
    ∀ᵐ x ∂πN n, mix u p x ≤ M := by
  have hperm : ∀ e : Equiv.Perm (Idx n), ∀ᵐ x ∂πN n, u (x ∘ e) ^ 2 ≤ M := by
    intro e
    exact (gas_permute e).quasiMeasurePreserving.ae hb
  filter_upwards [ae_all_iff.mpr hperm] with x hx
  exact mix_cap_at u hp hp' hM x hx

end Cluster

end Landau
