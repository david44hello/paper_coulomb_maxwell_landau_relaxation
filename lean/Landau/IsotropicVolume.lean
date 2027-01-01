-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.FlatMeasure
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

private lemma haar_preserving_of_norm
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (e : E ≃ₗ[ℝ] F) (T : E →ₗ[ℝ] E)
    (h : ∀ x, ‖e (T x)‖ = ‖e x‖) :
    MeasurePreserving T μ μ := by
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  have hm : Measurable T :=
    T.continuous_of_finiteDimensional.measurable
  have hinj : Function.Injective T := by
    intro x y hxy
    have hz := h (x - y)
    rw [map_sub T, hxy, sub_self, map_zero, norm_zero] at hz
    apply sub_eq_zero.mp
    apply e.injective
    rw [map_zero]
    exact norm_eq_zero.mp hz.symm
  have hsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp hinj
  let a : E ≃ₗ[ℝ] E :=
    { toFun := T
      invFun := Function.invFun T
      left_inv := Function.leftInverse_invFun hinj
      right_inv := Function.rightInverse_invFun hsurj
      map_add' := fun x y => map_add T x y
      map_smul' := fun c x => map_smul T c x }
  have hd : LinearMap.det T ≠ 0 := by
    have ha := (LinearEquiv.det a).ne_zero
    rw [LinearEquiv.coe_det] at ha
    exact ha
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, μ.map T = c • μ := by
    exact ⟨_, Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd⟩
  let s : Set E := {x | ‖e x‖ ≤ 1}
  have hsc : IsCompact s := by
    have hs : s = e.symm '' Metric.closedBall (0 : F) 1 := by
      ext x
      change ‖e x‖ ≤ 1 ↔ ∃ y ∈ Metric.closedBall (0 : F) 1, e.symm y = x
      constructor
      · intro hx
        exact ⟨e x, by simpa [Metric.mem_closedBall] using hx,
          e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [Metric.mem_closedBall] using hy
    rw [hs]
    exact (isCompact_closedBall (0 : F) 1).image
      e.symm.toLinearMap.continuous_of_finiteDimensional
  have hs₀ : μ s ≠ 0 := by
    have he : Continuous (fun x => ‖e x‖) :=
      e.toLinearMap.continuous_of_finiteDimensional.norm
    have ho : IsOpen {x | ‖e x‖ < 1} :=
      isOpen_lt he continuous_const
    have hp : 0 < μ {x | ‖e x‖ < 1} :=
      ho.measure_pos μ ⟨0, by simp⟩
    have hsub : {x | ‖e x‖ < 1} ⊆ s := by
      intro x hx
      change ‖e x‖ < 1 at hx
      change ‖e x‖ ≤ 1
      exact hx.le
    exact (hp.trans_le (measure_mono hsub)).ne'
  have hs_fin : μ s ≠ ⊤ := hsc.measure_lt_top.ne
  have hinv : T ⁻¹' s = s := by
    ext x
    change ‖e (T x)‖ ≤ 1 ↔ ‖e x‖ ≤ 1
    rw [h x]
  have hmul : c * μ s = μ s := by
    calc
      c * μ s = (c • μ) s := by
        rw [Measure.smul_apply, smul_eq_mul]
      _ = μ s := by
        rw [← hc, Measure.map_apply hm hsc.measurableSet, hinv]
  have hc₁ : c = 1 := by
    calc
      c = c * (μ s * (μ s)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hs₀ hs_fin, mul_one]
      _ = 1 := by
        rw [← mul_assoc, hmul, ENNReal.mul_inv_cancel hs₀ hs_fin]
  exact ⟨hm, by rw [hc, hc₁, one_smul]⟩

theorem volume_move {U : Op n} (hu : Orth U) :
    MeasurePreserving (move U) (flatVol n) (flatVol n) := by
  let e : Gas n ≃ₗ[ℝ] Flat n :=
    { toFun := fun x => WithLp.toLp 2 x
      invFun := fun z => WithLp.ofLp z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : Gas n →ₗ[ℝ] Gas n :=
    e.symm.toLinearMap.comp (U.toLinearMap.comp e.toLinearMap)
  have hT : ∀ x, ‖e (T x)‖ = ‖e x‖ := by
    intro x
    change ‖e (e.symm (U (e x)))‖ = ‖e x‖
    rw [e.apply_symm_apply, hu.1]
  unfold flatVol
  exact haar_preserving_of_norm
    (Measure.pi (fun _ : Idx n => (volume : Measure V))) e T hT

end Isotropic

end Landau
