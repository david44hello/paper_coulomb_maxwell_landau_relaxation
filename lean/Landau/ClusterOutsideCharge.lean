-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterConfined
public import Landau.ClusterConfinedCharge
public import Landau.ClusterPacketsBound
public import Landau.ClusterBall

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

theorem outside_charge (proj : ProjectionLaw) (ha0 : 0 < a) :
    ∃ W : ℝ, 0 < W ∧ ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
    {ν : Measure (Data A)} {R δ α ε : ℝ} {f : V → ℝ},
    Polar r ν → Regime R δ a → Group R A → Profile R δ a f →
    0 < α → α ≤ 1 → 0 < ε → ∀ i ∈ A, ∀ j ∉ A,
    (∫ x, residue A f i x * onSlab R δ a (x i) * singular α ε (x i) (x j) ∂πN n) ≤
      W * normMass (packet A f) := by
  obtain ⟨C, hC, hmix⟩ := mixed_singular_bound proj
  obtain ⟨B, hB, hball⟩ := ball_measure
  refine ⟨C * (exp 100 * B * 27 / a), by positivity, ?_⟩
  intro n m A r ν R δ α ε f hp h hA hf ha ha' he i hi j hj
  let p : ↥A := ⟨i, hi⟩
  let w : Data A → ℝ := fun y => without f p y * onSlab R δ a (y p)
  have hw := bounded_without hf p
  have hlocal : LocalWeight R δ a w :=
    ⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩
  have hw_eq : ∀ x : Gas n, w (readout A x) =
      residue A f i x * onSlab R δ a (x i) :=
    hw.2.2.2
  have hm := hmix hp h hA hlocal ha ha' he i hi j hj
  simp only [hw_eq] at hm
  have hd : 0 < 3 * δ := mul_pos (by norm_num) h.thin
  have hs := packet_slab_control hp h hA hf p hB
    (hball (pole R) (3 * δ) hd)
  rw [mul_assoc C]
  exact hm.trans (mul_le_mul_of_nonneg_left hs hC.le)

end Cluster

end Landau
