-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.NormalDensity
public import Landau.PermutationGraph

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem mix_integral (hu : ContDiff ℝ ∞ u) (p : ℝ) {g : Field n}
    (hg : Measurable g) (hi : Integrable g (πN n))
    (hs : ∀ (e : Equiv.Perm (Idx n)) x, g (x ∘ e) = g x) :
    (∫ x, mix u p x * g x ∂πN n) =
      (1-p) * (∫ x, g x ∂πN n) + p * shellTest u g := by
  let F : Field n := fun x => u x ^ 2 * g x
  have hsq : Continuous (fun x => u x ^ 2) := hu.continuous.pow 2
  have hFm : Measurable F := hsq.measurable.mul hg
  have hFi : Integrable F (πN n) := by
    have hb := shell_bounded hsq ⊤
    exact hb.integrable_mul (memLp_one_iff_integrable.mpr hi)
  have hcomp (e : Equiv.Perm (Idx n)) :
      Integrable (fun x : Gas n => F (x ∘ e)) (πN n) := by
    have hm := gas_permute e
    have hmap : Integrable F ((πN n).map (fun x : Gas n => x ∘ e)) := by
      rw [hm.map_eq]
      exact hFi
    exact (integrable_map_measure hFm.aestronglyMeasurable
      hm.measurable.aemeasurable).mp hmap
  have hterm (e : Equiv.Perm (Idx n)) :
      (∫ x : Gas n, F (x ∘ e) ∂πN n) = shellTest u g := by
    have hm := gas_permute e
    have h := integral_map (μ := πN n) hm.measurable.aemeasurable
      hFm.aestronglyMeasurable
    rw [hm.map_eq] at h
    exact h.symm
  let N : ℝ := Fintype.card (Equiv.Perm (Idx n))
  have hN : N ≠ 0 := by
    unfold N
    exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  let S : Field n := fun x => ∑ e : Equiv.Perm (Idx n), F (x ∘ e)
  have hSi : Integrable S (πN n) := by
    unfold S
    apply integrable_finsetSum
    intro e _
    exact hcomp e
  have hsum : (∫ x, S x ∂πN n) = N * shellTest u g := by
    unfold S
    rw [integral_finsetSum]
    · simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    · intro e _
      exact hcomp e
  have hmix (x : Gas n) :
      mix u p x * g x = (1-p) * g x + (p / N) * S x := by
    simp only [mix, average, S, F, hs, ← Finset.sum_mul, N]
    ring
  simp_rw [hmix]
  rw [integral_add (hi.const_mul (1-p)) (hSi.const_mul (p / N)),
      integral_const_mul, integral_const_mul, hsum,
      ← mul_assoc (p / N) N, div_mul_cancel₀ p hN]

end Cluster

end Landau
