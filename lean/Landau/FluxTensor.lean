-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_tensor_prod {n : ℕ} (f : V → ℝ) (x : Gas n)
    (hx : ∀ k, 0 ≤ f (x k)) (s : Finset (Idx n)) :
    ENNReal.ofReal ((∏ k ∈ s, √(f (x k))) ^ 2) =
      ∏ k ∈ s, ENNReal.ofReal (f (x k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_pow,
      Real.sq_sqrt (hx a), ENNReal.ofReal_mul (hx a), ih]

theorem flux_tensor {n : ℕ} {f : V → ℝ} (hf : Normalized f) (g : V → V)
    (γ : ℝ) (i j : Idx n) (hij : i ≠ j)
    (factor : ∀ x : Gas n, transportFlux f g i j x =
      (∏ k ∈ (Finset.univ.erase i).erase j, √(f (x k))) •
        cross (x i-x j) (√(f (x j)) • g (x i) - √(f (x i)) • g (x j))) :
    ∀ᵐ x ∂flatVol n, pairWeight γ (x i-x j) * ENNReal.ofReal (‖transportFlux f g i j x‖^2) =
      (pairWeight γ (x i-x j) * ENNReal.ofReal
        (‖cross (x i-x j) (√(f (x j)) • g (x i) - √(f (x i)) • g (x j))‖^2)) *
      ∏ k ∈ (Finset.univ.erase i).erase j, ENNReal.ofReal (f (x k)) := by
  have hnonneg : ∀ᵐ x ∂flatVol n, ∀ k, 0 ≤ f (x k) := by
    rw [ae_all_iff]
    intro k
    have heval : Measure.QuasiMeasurePreserving (fun x : Gas n => x k)
        (flatVol n) (volume : Measure V) := by
      unfold flatVol
      apply Measure.quasiMeasurePreserving_eval
    obtain ⟨_, hac⟩ := heval
    have hmeas : Measurable (fun x : Gas n => x k) :=
      measurable_pi_apply k
    have hs : MeasurableSet {v : V | 0 ≤ f v} :=
      measurableSet_le measurable_const hf.density.meas
    have hnull : (volume : Measure V) {v : V | 0 ≤ f v}ᶜ = 0 :=
      hf.density.nonneg
    have hmap := hac hnull
    rw [Measure.map_apply hmeas hs.compl] at hmap
    exact hmap
  filter_upwards [hnonneg] with x hx
  rw [factor x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _), flux_tensor_prod f x hx]
  ac_rfl

end Landau
