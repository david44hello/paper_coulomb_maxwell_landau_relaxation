-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterVelocity
public import Landau.ClusterMixedRate
public import Landau.ClusterOnSlab
public import Landau.ClusterPacket
public import Landau.FluxMeas
public import Landau.NormalDensity
public import Landau.SquareFields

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

private def rateCharge (A : Finset (Idx n)) (f : V → ℝ)
    (R δ a α ε : ℝ) (i j : Idx n) (x : Gas n) : ℝ :=
  if i ∈ A then
    residue A f i x * onSlab R δ a (x i) * singular α ε (x i) (x j)
  else 0

private lemma rate_power_cont (he : 0 < ε) (b : ℝ) (i j : Idx n) :
    Continuous (fun x : Gas n => (‖x i - x j‖^2 + ε)^b) := by
  have hb : Continuous (fun x : Gas n => ‖x i - x j‖^2 + ε) := by
    fun_prop
  apply hb.rpow_const
  intro x
  left
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne'

private lemma rate_integrable {g : Field n} (hg : Continuous g) :
    Integrable g (πN n) := by
  exact memLp_one_iff_integrable.mp (shell_bounded hg 1)

private lemma rateCharge_integrable (hf : Profile R δ a f)
    (he : 0 < ε) (α : ℝ) (A : Finset (Idx n)) (i j : Idx n) :
    Integrable (rateCharge A f R δ a α ε i j) (πN n) := by
  by_cases hi : i ∈ A
  · let s : Set (Gas n) := (fun x : Gas n => x i) ⁻¹' slab R δ a
    have hs : MeasurableSet s :=
      (slab_meas R δ a).preimage (measurable_pi_apply i)
    let g : Field n := fun x =>
      residue A f i x * singular α ε (x i) (x j)
    have hr : Continuous (fun x : Gas n => residue A f i x) := by
      have hp : Continuous (packet (A.erase i) f) :=
        (packet_smooth hf.smooth (A.erase i)).continuous
      simp only [residue, pow_two]
      exact continuous_mul.comp (hp.prodMk hp)
    have hg : Continuous g := by
      exact continuous_mul.comp (hr.prodMk (rate_power_cont he (-α/2) i j))
    have heq : rateCharge A f R δ a α ε i j = s.indicator g := by
      funext x
      by_cases hx : x i ∈ slab R δ a <;>
        simp [rateCharge, hi, onSlab, Set.indicator, s, g, hx]
    rw [heq]
    exact (rate_integrable hg).indicator hs
  · have hz : rateCharge A f R δ a α ε i j = fun _ => (0 : ℝ) := by
      funext x
      simp [rateCharge, hi]
    rw [hz]
    exact rate_integrable continuous_const

private lemma integral_rateCharge (A : Finset (Idx n)) (f : V → ℝ)
    (R δ a α ε : ℝ) (i j : Idx n) :
    (∫ x, rateCharge A f R δ a α ε i j x ∂πN n) =
      if i ∈ A then (∫ x, residue A f i x * onSlab R δ a (x i) *
        singular α ε (x i) (x j) ∂πN n) else 0 := by
  by_cases hi : i ∈ A <;> simp [rateCharge, hi]

private lemma rateCharge_one (h : Regime R δ a) (hf : Profile R δ a f)
    (he : 0 < ε) (α : ℝ) (A : Finset (Idx n)) (i j : Idx n) (x : Gas n) :
    2 * singular α ε (x i) (x j) * ‖grad (packet A f) x i‖^2 ≤
      2 * (3*(32/(a*δ))^2) * rateCharge A f R δ a α ε i j x := by
  have hs : 0 ≤ 2 * singular α ε (x i) (x j) := by
    unfold singular
    positivity
  refine (mul_le_mul_of_nonneg_left (packet_cost_one h hf A i x) hs).trans ?_
  apply le_of_eq
  by_cases hi : i ∈ A
  · simp only [rateCharge, if_pos hi, onSlab]
    ring
  · simp [rateCharge, hi]

private lemma rateCharge_pair (h : Regime R δ a) (hf : Profile R δ a f)
    (ha : 0 < α) (he : 0 < ε) (A : Finset (Idx n)) (i j : Idx n) (x : Gas n) :
    softCoeff (-2-α) ε i j x * ‖rotation (packet A f) i j x‖^2 ≤
      2 * (3*(32/(a*δ))^2) *
        (rateCharge A f R δ a α ε i j x +
          rateCharge A f R δ a α ε j i x) := by
  have hij := rateCharge_one h hf he α A i j x
  have hji := rateCharge_one h hf he α A j i x
  have hsymm : singular α ε (x i) (x j) = singular α ε (x j) (x i) := by
    unfold singular
    rw [norm_sub_rev (x i) (x j)]
  rw [← hsymm] at hji
  have hp := pair_rate_point (v := x i) (w := x j)
    (a := grad (packet A f) x i) (b := grad (packet A f) x j) ha he
  rw [mul_add] at hp
  rw [mul_add]
  exact hp.trans (add_le_add hij hji)

private lemma rate_rotation_integrable (hf : Profile R δ a f)
    (he : 0 < ε) (α : ℝ) (A : Finset (Idx n)) (i j : Idx n) :
    Integrable (fun x : Gas n =>
      softCoeff (-2-α) ε i j x * ‖rotation (packet A f) i j x‖^2) (πN n) := by
  apply rate_integrable
  have hr : Continuous (fun x : Gas n => ‖rotation (packet A f) i j x‖) :=
    (rotation_cont (packet_smooth hf.smooth A) i j).norm
  have hsq : Continuous (fun x : Gas n => ‖rotation (packet A f) i j x‖^2) := by
    simp only [pow_two]
    exact continuous_mul.comp (hr.prodMk hr)
  have hw := rate_power_cont he ((-2-α)/2) i j
  exact continuous_mul.comp (hw.prodMk hsq)

theorem regular_rate_bound (h : Regime R δ a) (hf : Profile R δ a f)
    (ha : 0 < α) (he : 0 < ε) (i j : Idx n) :
    (∫ x, softCoeff (-2-α) ε i j x * ‖rotation (packet A f) i j x‖^2 ∂πN n) ≤
      2 * (3*(32/(a*δ))^2) * (
        (if i ∈ A then (∫ x, residue A f i x * onSlab R δ a (x i) *
          singular α ε (x i) (x j) ∂πN n) else 0) +
        (if j ∈ A then (∫ x, residue A f j x * onSlab R δ a (x j) *
          singular α ε (x j) (x i) ∂πN n) else 0)) := by
  have hi := rateCharge_integrable hf he α A i j
  have hj := rateCharge_integrable hf he α A j i
  have hl := rate_rotation_integrable hf he α A i j
  have hr := (hi.add hj).const_mul (2 * (3*(32/(a*δ))^2))
  rw [← integral_rateCharge A f R δ a α ε i j,
      ← integral_rateCharge A f R δ a α ε j i,
      ← integral_add hi hj, ← integral_const_mul]
  apply integral_mono hl hr
  intro x
  exact rateCharge_pair h hf ha he A i j x

end Cluster

end Landau
