-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Normalize
public import Landau.GasReference
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma continuous_vec {X : Type*} [TopologicalSpace X]
    {u : X → Fin 3 → ℝ} (hu : ∀ k, Continuous (fun x => u x k)) :
    Continuous (fun x => (WithLp.toLp 2 (u x) : V)) := by
  let e : (Fin 3 → ℝ) →ₗ[ℝ] V :=
    { toFun := fun v => WithLp.toLp 2 v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.continuous_of_finiteDimensional.comp (continuous_pi hu)

private lemma continuous_coord {X : Type*} [TopologicalSpace X]
    {u : X → V} (hu : Continuous u) (k : Fin 3) :
    Continuous (fun x => (u x).ofLp k) := by
  let e : V →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => v.ofLp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : Continuous (fun x => (u x).ofLp) :=
    e.continuous_of_finiteDimensional.comp hu
  exact continuous_pi_iff.mp h k

private lemma continuous_cross {X : Type*} [TopologicalSpace X]
    {a b : X → V} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => cross (a x) (b x)) := by
  have A := continuous_coord ha
  have B := continuous_coord hb
  unfold cross
  apply continuous_vec
  intro k
  fin_cases k
  · exact ((A 1).mul (B 2)).sub ((A 2).mul (B 1))
  · exact ((A 2).mul (B 0)).sub ((A 0).mul (B 2))
  · exact ((A 0).mul (B 1)).sub ((A 1).mul (B 0))

theorem rotation_cont {n : ℕ} {f : Field n} (hf : ContDiff ℝ ∞ f) (i j : Idx n) :
    Continuous (rotation f i j) := by
  have hd : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp)
  have hgrad (l : Idx n) : Continuous (fun x => grad f x l) := by
    unfold grad
    apply continuous_vec
    intro k
    exact hd.clm_apply continuous_const
  unfold rotation
  apply continuous_cross
  · exact (continuous_apply i).sub (continuous_apply j)
  · exact (hgrad i).sub (hgrad j)

theorem rotation_cost {n : ℕ} {g : Flux n} (hg : ∀ i j, MemLp (g i j) 2 (πN n)) :
    cost 0 g ≠ ⊤ := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hfinite (i j : Idx n) :
      (∫⁻ x, ENNReal.ofReal (‖g i j x‖ ^ 2) ∂πN n) ≠ ⊤ := by
    have hmem : MemLp (g i j) (↑(2 : ℕ) : ℝ≥0∞) (πN n) := by
      simpa using hg i j
    have hint : Integrable (fun x => ‖g i j x‖ ^ 2) (πN n) := by
      apply hmem.integrable_norm_pow <;> norm_num
    have hnonneg : ∀ᵐ x ∂πN n, 0 ≤ ‖g i j x‖ ^ 2 :=
      ae_of_all _ fun x => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    exact ENNReal.ofReal_ne_top
  simp only [cost, pairWeight, zero_div, ENNReal.rpow_zero, one_mul]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  refine ENNReal.sum_ne_top.mpr fun i _ => ?_
  exact ENNReal.sum_ne_top.mpr fun j _ => hfinite i j

end Landau
