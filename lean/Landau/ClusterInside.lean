-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterClosePoint
public import Landau.ClusterThinChoice
public import Landau.ClusterSlabSingular
public import Landau.ClusterPointwiseGain
public import Landau.ClusterPowerCost
public import Landau.ClusterCloseCharge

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

/-- A fixed aspect can be chosen before the particle number and before
regularization. At this aspect the close pairs lose at most half the gain. -/
theorem inside_gain (hk : 5 ≤ k) :
    ∃ a c : ℝ, 0 < a ∧ a ≤ 1/4 ∧ 0 < c ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m} {ν : Measure (Data A)}
    {R δ ε : ℝ} {f : V → ℝ}, Polar r ν → Regime R δ a → Group R A →
    Profile R δ a f → 0 < ε → ε ≤ (a*δ)^2 → ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
    c * R^(2*k-2) * δ^(-α) * normMass (packet A f) ≤
      shellTest (packet A f) (fun x => changeQ α ε k (x i) (x j)) := by
  obtain ⟨K,hK,hgain⟩ := positive_with_loss hk
  obtain ⟨C,hC,hball⟩ := ball_singular
  obtain ⟨hl,hu⟩ := positive_constants hk
  let c := lower k/136
  let B := 64 * upper k + 17*c
  have hc : 0 < c := by unfold c; positivity
  have hB : 0 < B := by unfold B; positivity
  have hK0 : 0 < K := by linarith
  obtain ⟨a,ha0,ha1,hs,hsmall⟩ := aspect_choice hK
    (show 0 < B * (exp 100 * C * K^2) by positivity) hc
  refine ⟨a,c/2,ha0,ha1,half_pos hc,?_⟩
  intro α ha ha' n m A r ν R δ ε f hp h hA hf he he' i hi j hj hij
  have hR := h.bounds.1
  have hd := h.thin
  have hz : 0 ≤ normMass (packet A f) := integral_nonneg fun _ => sq_nonneg _
  let l : ↥A := ⟨i,hi⟩
  let t : ↥A := ⟨j,hj⟩
  have hlt : l ≠ t := fun e => hij (congrArg Subtype.val e)
  obtain ⟨hgi,hg⟩ := close_charge hp h hA hf l t hlt ha ha' he hK hs hC
    (fun z => hball α ha ha' ε he z _ (by positivity))
  have hum := packet_smooth hf.smooth A
  have hu2 : Integrable (fun x => packet A f x ^ 2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hum.continuous.pow 2) 1)
  let P := R^(2*k-2)
  let T := δ^(-α)
  have hP : 0 < P := by unfold P; positivity
  have hT : 0 < T := by unfold T; positivity
  have hq := integral_mono ((hu2.const_mul (c*P*T)).sub (hgi.const_mul (B*P)))
    (shell_test_int hum hk α he i j)
    (weighted_gain h hf l t he α k (mul_pos hB hP).le (hgain α ha ha' _ _ _ h ε he he'))
  simp only [Pi.sub_apply] at hq
  rw [integral_sub (hu2.const_mul (c*P*T)) (hgi.const_mul (B*P)),
    integral_const_mul, integral_const_mul] at hq
  refine le_trans ?_ hq
  have hg' := mul_le_mul_of_nonneg_left hg (mul_pos hB hP).le
  have hs' := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (mul_pos hP hT).le hz)
  refine le_trans ?_ (sub_le_sub_left hg' (c*P*T*normMass (packet A f)))
  change c/2 * P * T * normMass (packet A f) ≤
    c*P*T*normMass (packet A f) - B*P*(exp 100*C*K^2*a*T*normMass (packet A f))
  linarith only [hs']

end Cluster

end Landau
