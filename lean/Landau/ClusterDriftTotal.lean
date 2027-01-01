-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterQZero
public import Landau.ClusterQAverage
public import Landau.ClusterDriftCount
public import Landau.ClusterDriftPerm
public import Landau.ClusterConstruction
public import Landau.ClusterStationary
public import Landau.ClusterDriftPass
public import Landau.GaussianPair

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

theorem drift_total (hf : Profile R δ a f) (hA : Group R A)
    (hk : 5 ≤ k) (he : 0 < ε) {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hin : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      U * normMass (packet A f) ≤
        shellTest (packet A f) (fun x => changeQ α ε k (x i) (x j)))
    (hout : ∀ i ∈ A, ∀ j ∉ A, -(W * normMass (packet A f)) ≤
        shellTest (packet A f) (fun x => changeQ α ε k (x i) (x j))) :
    ((A.card : ℝ)^2/2 * U - 2*A.card*Count n*W) / (2*Count n*(Count n-1)) *
      normMass (packet A f) ≤ shellTest (packet A f) (drift (-2-α) ε (fun s => s^k)) := by
  let Q : Idx n → Idx n → ℝ :=
    fun i j => shellTest (packet A f) (fun x => changeQ α ε k (x i) (x j))
  have h0 (i : Idx n) : Q i i = 0 := by
    have hc (v : V) : cross v v = 0 := by unfold cross; rw [cross_self]; rfl
    simp [Q, shellTest, changeQ, pairQ, hc]
  have hs (i j : Idx n) : Q i j = Q j i := by
    simp only [Q, shellTest, changeQ]
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg (_ * ·) (q_symm _ _ _ (x i) (x j))
  have hz : 0 ≤ normMass (packet A f) := integral_nonneg fun x => sq_nonneg _
  have hl := lower_tiers (mul_nonneg hU hz) (mul_nonneg hW hz) Q A hA.pair h0 hin hout
    (fun i hi j hj => (hout j hj i hi).trans_eq (hs j i))
    (fun i hi j hj => (free_drift_zero hi hj hf hk he α).ge)
  have hN : 1 < Count n := by unfold Count; norm_cast; omega
  rw [drift_sum (packet_smooth hf.smooth A) hk he α, div_mul_eq_mul_div,
    sub_mul, mul_assoc ((A.card : ℝ)^2/2), mul_assoc (2 * A.card * Count n)]
  exact div_le_div_of_nonneg_right hl (by have := sub_pos.mpr hN; positivity)

theorem limit_candidate (hf : Profile R δ a f) (hk : 5 ≤ k)
    {p J : ℝ} (hp : 0 < p) (hZ : 0 < normMass (packet A f))
    {S : Flow n} (hs : Canonical (-2-α) S) (hl : radialLimit (-2-α) S)
    (hb : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      J * normMass (packet A f) ≤ shellTest (packet A f) (drift (-2-α) ε (fun s => s^k))) :
    p * J ≤ ∫ x, candidate A f p x * drift (-2-α) 0 (fun s => s^k) x ∂πN n := by
  let _ := gas_probability n
  have hφ := (unshifted_smooth (k := k) (by linarith)).1
  have hm := measurable_drift (n:=n) (-2-α) 0 _ hφ
  have hi := (hl _ hφ).1.2.1.integrable (by norm_num)
  have ht := drift_from_pairs hl (packet_smooth hf.smooth A) hk hb
  rw [candidate_test hf p hZ hm hi (drift_perm _ _ _), zero_drift S hs hl hφ, mul_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hZ).mpr ht

end Cluster

end Landau
