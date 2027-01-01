-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Translated

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private theorem hot_continuous_coords {n : ℕ} {a : Gas n → V} :
    Continuous a ↔ ∀ k : Fin 3, Continuous (fun x => a x k) := by
  let e : V ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => v.ofLp
      invFun := fun v => WithLp.toLp 2 v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · intro ha k
    have h : Continuous (fun x => (a x).ofLp) :=
      e.toLinearMap.continuous_of_finiteDimensional.comp ha
    exact (continuous_apply k).comp h
  · intro ha
    have h : Continuous (fun x => (a x).ofLp) := continuous_pi ha
    exact e.symm.toLinearMap.continuous_of_finiteDimensional.comp h

private theorem hot_continuous_cross {n : ℕ} {a b : Gas n → V}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => cross (a x) (b x)) := by
  have ha' := hot_continuous_coords.mp ha
  have hb' := hot_continuous_coords.mp hb
  apply hot_continuous_coords.mpr
  intro k
  fin_cases k
  · exact ((ha' 1).mul (hb' 2)).sub ((ha' 2).mul (hb' 1))
  · exact ((ha' 2).mul (hb' 0)).sub ((ha' 0).mul (hb' 2))
  · exact ((ha' 0).mul (hb' 1)).sub ((ha' 1).mul (hb' 0))

private theorem hot_continuous_rotation {n : ℕ} {f : Field n}
    (hf : ContDiff ℝ ∞ f) (i j : Idx n) :
    Continuous (rotation f i j) := by
  have hd : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp)
  have hgrad (l : Idx n) : Continuous (fun x => grad f x l) := by
    apply hot_continuous_coords.mpr
    intro k
    change Continuous (fun x : Gas n =>
      fderiv ℝ f x (Pi.single l (EuclideanSpace.single k 1)))
    exact hd.clm_apply continuous_const
  unfold rotation
  apply hot_continuous_cross
  · exact (continuous_apply i).sub (continuous_apply j)
  · exact (hgrad i).sub (hgrad j)

private theorem hot_tendsto_pull_sub {n : ℕ}
    {μ ν : Measure (Gas n)} {A : Gas n → Gas n}
    (hp : MeasurePreserving A μ ν)
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {v : ℕ → Gas n → E} {w : Gas n → E}
    (hv : ∀ k, Continuous (v k)) (hw : MemLp w 2 ν)
    (h : Tendsto (fun k => eLpNorm (v k - w) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((v k ∘ A) - (w ∘ A)) 2 μ) atTop (𝓝 0) := by
  refine h.congr' (Eventually.of_forall fun k => ?_)
  change eLpNorm (v k - w) 2 ν = eLpNorm ((v k - w) ∘ A) 2 μ
  have hm : AEStronglyMeasurable (v k - w) ν :=
    (hv k).aestronglyMeasurable.sub hw.aestronglyMeasurable
  symm
  apply eLpNorm_comp_measurePreserving <;> assumption

theorem graph_pull {n : ℕ} {μ ν : Measure (Gas n)} {A : Gas n → Gas n}
    (hp : MeasurePreserving A μ ν) (hs : ContDiff ℝ ∞ A)
    (hr : ∀ f : Field n, Differentiable ℝ f → ∀ x i j, rotation (f ∘ A) i j x = rotation f i j (A x))
    {f : Field n} {g : Flux n} (hg : graphFor ν f g) :
    graphFor μ (f ∘ A) (fun i j => g i j ∘ A) := by
  rcases hg with ⟨hf, hflux, u, hu, huf, hug⟩
  refine ⟨hf.comp_measurePreserving hp,
    fun i j => (hflux i j).comp_measurePreserving hp,
    fun k => u k ∘ A, fun k => (hu k).comp hs, ?_, ?_⟩
  · exact hot_tendsto_pull_sub hp (v := u)
      (fun k => (hu k).continuous) hf huf
  · intro i j
    have hrot (k : ℕ) :
        rotation (u k ∘ A) i j = rotation (u k) i j ∘ A := by
      funext x
      exact hr (u k) ((hu k).differentiable (by simp)) x i j
    simp only [hrot]
    exact hot_tendsto_pull_sub hp (v := fun k => rotation (u k) i j)
      (fun k => hot_continuous_rotation (hu k) i j)
      (hflux i j) (hug i j)

end Landau
