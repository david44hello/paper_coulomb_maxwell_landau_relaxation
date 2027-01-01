-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterTransfer
public import Landau.ClusterCloseTest
public import Landau.ClusterControlClose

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

theorem close_charge (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (i j : ↥A) (hij : i ≠ j) (ha : 0 < α) (ha' : α ≤ 1)
    (he : 0 < ε) {K C : ℝ} (hK : 128 ≤ K) (hs : K*a ≤ 1) (hc : 0 < C)
    (hb : ∀ z : V, (∫ v in Metric.ball z (K*a*δ), singular α ε v z) ≤ C*(K*a*δ)^(3-α)) :
    let g := fun x => residue A f i.val x * closeKernel α ε R δ a (K*a*δ) i j (readout A x)
    Integrable g (πN n) ∧ (∫ x, g x ∂πN n) ≤
      exp 100 * C * K^2 * a * δ^(-α) * normMass (packet A f) := by
  intro g
  have hK0 : 0 < K := by linarith
  have hd : 0 < K*a*δ := mul_pos (mul_pos hK0 h.bounds.2.1) h.thin
  have ht := close_test ha ha' he h hd hb i j hij
  have hD : 0 ≤ C*(K*a*δ)^(3-α) :=
    mul_nonneg hc.le (Real.rpow_nonneg hd.le _)
  constructor
  · letI : IsProbabilityMeasure (πN n) := gas_probability n
    obtain ⟨B, hB⟩ := ht.2.1
    have hw := (joint_data hf i).2.2
    have hg : Boxed g B := by
      constructor
      · have hm : Measurable (residue A f i.val) := by
          have heq : residue A f i.val = (fun x => without f i (readout A x)) :=
            funext (data_residue A f i)
          rw [heq]
          exact hw.1.comp (readout_meas A)
        exact hm.mul (ht.1.comp (readout_meas A))
      · intro x
        dsimp only [g]
        rw [data_residue A f i x]
        have hx := hw.2.1 (readout A x)
        have hy := hB (readout A x)
        exact ⟨mul_nonneg hx.1 hy.1,
          (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩
    exact hg.integrable
  · have hmass : 0 ≤ normMass (packet A f) := by
      unfold normMass
      exact integral_nonneg (fun x => sq_nonneg _)
    exact (integrate_residue hp h hA hf i hD ht).trans
      (mul_le_mul_of_nonneg_right (close_scale ha ha' h hK hs hc) hmass)

end Cluster

end Landau
