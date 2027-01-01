-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterConstruction
public import Landau.ClusterTotalMoment
public import Landau.ClusterPermPower
public import Landau.ClusterDriftPerm
public import Landau.ClusterPowerAverage
public import Landau.ClusterPacketPower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private lemma mc_mean_continuous (n : ℕ) (hk : 5 ≤ k) :
    Continuous (meanPower (n := n) k) := by
  have hpow : ∀ i : Idx n, Continuous (fun x : Gas n => ‖x i‖ ^ (2*k)) := by
    intro i
    apply Continuous.rpow_const
    · exact (continuous_apply i).norm
    · intro x
      right
      linarith
  unfold meanPower
  exact (continuous_finsetSum Finset.univ (fun i _ => hpow i)).div_const _

private lemma mc_const_sum (n : ℕ) (b : ℝ) :
    (∑ _i : Idx n, b) = Count n * b := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Idx, Fintype.card_fin, Count]

private lemma mc_ordinary_bound {C : ℝ} (hk : 5 ≤ k)
    (h0 : ∀ i : Idx n, (∫ y : Gas n, ‖y i‖^(2*k) ∂πN n) ≤ C) :
    (∫ x : Gas n, meanPower k x ∂πN n) ≤ C := by
  have havg := moment_average (u := fun _ : Gas n => (1 : ℝ))
    contDiff_const hk
  simp only [shellTest, one_pow, one_mul] at havg
  rw [havg, div_le_iff₀ (count_pos n), mul_comm C, ← mc_const_sum]
  exact Finset.sum_le_sum (fun i _ => h0 i)

private lemma mc_packet_sum {B C : ℝ} (v : Idx n → ℝ)
    (hC : 0 < C) (hZ : 0 < Z)
    (hin : ∀ i ∈ A, v i ≤ B * Z)
    (hout : ∀ i ∉ A, v i ≤ C * Z) :
    (∑ i, v i) ≤ ((A.card : ℝ) * B + Count n * C) * Z := by
  have hfilter : (Finset.univ.filter fun i : Idx n => i ∈ A) = A := by
    ext i
    simp
  calc
    (∑ i, v i) ≤
        ∑ i : Idx n, ((if i ∈ A then B * Z else 0) + C * Z) := by
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases hi : i ∈ A
      · rw [if_pos hi]
        exact (hin i hi).trans
          (le_add_of_nonneg_right (mul_nonneg hC.le hZ.le))
      · rw [if_neg hi, zero_add]
        exact hout i hi
    _ = ((A.card : ℝ) * B + Count n * C) * Z := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter,
        mc_const_sum, Finset.sum_const, nsmul_eq_mul]
      ring

private lemma mc_mix_bound {S D N T C p : ℝ}
    (hZ : 0 < Z) (hN : 0 < N) (hp : 0 < p) (hp' : p < 1)
    (hT : T ≤ C) (hS : S ≤ D * Z) :
    (1-p) * T + p * (Z⁻¹ * (S / N)) ≤
      (1-p) * C + p * D / N := by
  have hdiv : Z⁻¹ * (S / N) ≤ D / N := by
    rw [← mul_div_assoc, mul_comm Z⁻¹ S, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hZ).mpr hS) hN.le
  rw [mul_div_assoc p D N]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hp'.le))
    (mul_le_mul_of_nonneg_left hdiv hp.le)

theorem mean_candidate_bound (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (hk : 5 ≤ k) {p C : ℝ} (hC : 0 < C)
    (hp : 0 < p) (hp' : p < 1) (he : p * R^(2*k-2) = 1)
    (hZ : 0 < normMass (packet A f)) (hg : Good (candidate A f p))
    (h0 : ∀ i : Idx n, (∫ y : Gas n, ‖y i‖^(2*k) ∂πN n) ≤ C)
    (h1 : ∀ i ∉ A, shellTest (packet A f) (fun x => ‖x i‖^(2*k)) ≤
      C*normMass (packet A f)) :
    moment (πN n) (candidate A f p) k ≤ 2*C + 2^(2*k) := by
  have hc := mc_mean_continuous n hk
  have hi : Integrable (meanPower (n := n) k) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hc 1)
  have hsum :
      (∑ i : Idx n, shellTest (packet A f) (fun x => ‖x i‖^(2*k))) ≤
        ((A.card : ℝ) * (2*R)^(2*k) + Count n * C) *
          normMass (packet A f) := by
    exact mc_packet_sum (A := A) (B := (2*R)^(2*k))
      (fun i : Idx n => shellTest (packet A f) (fun x => ‖x i‖^(2*k)))
      hC hZ (packet_power_bound h hf hk) h1
  refine moment_split h.large hk hA hC hp hp' he ?_
  rw [← candidate_mean hg hk,
    candidate_test hf p hZ hc.measurable hi (power_perm k),
    moment_average (packet_smooth hf.smooth A) hk]
  exact mc_mix_bound hZ (count_pos n) hp hp'
    (mc_ordinary_bound hk h0) hsum

end Cluster

end Landau
