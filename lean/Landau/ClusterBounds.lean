-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterGeometry
public import Landau.ClusterTemperature
public import Landau.ClusterProjectionShift
public import Landau.ClusterCard
public import Landau.ClusterProjectBase
public import Landau.ClusterJointBorel
public import Landau.ClusterPacket
public import Landau.ClusterCoordinates
public import Landau.NormalDensity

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

theorem observed_bounds (h : Regime R δ a) (hA : Group R A) {y : Data A}
    (hy : confined R δ a y) :
    48 * (A.card:ℝ) ≤ observed y ∧ observed y ≤ Count n / 8 := by
  have hr := h.large
  have hl : (∑ _i : ↥A, (48:ℝ)) ≤ observed y := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [(slab_size h (hy i)).1]
  have hu : observed y ≤ ∑ _i : ↥A, (2*R)^2 := by
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (slab_size h (hy i)).2 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,nsmul_eq_mul] at hl hu
  constructor
  · linarith only [hl]
  · linarith only [hu,hA.upper]

theorem confined_reference (h : Regime R δ a) (hA : Group R A) (r : Frame A m)
    {y : Data A} (hy : confined R δ a y) :
    exp (-(Count n/2)) ≤ reference m y ∧ used m y ≤ Count n ∧
    Peel.variance m y ∈ Icc (1/2 : ℝ) 2 ∧ ‖offset m y‖ ≤ 1 := by
  obtain ⟨hl,hu⟩ := observed_bounds h hA hy
  obtain ⟨hg,_,hc,_,hr⟩ := group_counts h.large hA r
  obtain ⟨he,hT⟩ := bulk_range r hc hg hu
  have hN : 0 < Count n := by unfold Count; positivity
  refine ⟨?_,he,hT,offset_bound r h.large hr (fun i => (slab_size h (hy i)).2)⟩
  have hc' : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by have := hA.pair; omega)
  have hb := reference_bound r hg hc' y hl (by linarith)
  rw [reference,ite_eq_left (by linarith : used m y < 3*Count n),Real.exp_le_exp]
  linarith

theorem projected_mass (hp : Polar r ν) (hf : Profile R δ a f) (hA : Group R A) :
    Integrable (weightedData m (A:=A) f) volume ∧
      normMass (packet A f) = ∫ y : Data A, weightedData m f y := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by have := hA.pair; omega)
  have hm := (joint_data hf (⟨i,hi⟩ : ↥A)).1
  have h : Integrable (fun x => joint f (readout A x)) (πN n) := by
    simp_rw [← data_joint]
    exact memLp_one_iff_integrable.mp (shell_bounded ((packet_smooth hf.smooth A).continuous.pow 2) 1)
  obtain ⟨hint,he⟩ := project_test hp hm h
  refine ⟨hint,?_⟩
  simp_rw [← data_joint] at he
  exact he

end Cluster

end Landau
