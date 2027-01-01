-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem pg_single {n : ℕ} (e : Equiv.Perm (Idx n)) (i : Idx n) (s : V) :
    (Pi.single i s : Gas n) ∘ e = (Pi.single (e.symm i) s : Gas n) := by
  funext j
  rw [Function.comp_apply]
  by_cases h : e j = i
  · have h' : j = e.symm i := by rw [← h, Equiv.symm_apply_apply]
    rw [h, ← h', Pi.single_eq_same, Pi.single_eq_same]
  · have h' : j ≠ e.symm i := fun h2 => h (by rw [h2, Equiv.apply_symm_apply])
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private theorem pg_smooth {n : ℕ} (e : Equiv.Perm (Idx n)) {m : WithTop ℕ∞} {u : Field n}
    (hu : ContDiff ℝ m u) : ContDiff ℝ m (fun y : Gas n => u (y ∘ e)) := by
  let L : Gas n →L[ℝ] Gas n := ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (e j) : (Idx n → V) →L[ℝ] V)
  exact hu.comp L.contDiff

private theorem pg_grad {n : ℕ} (e : Equiv.Perm (Idx n)) {u : Field n}
    (hu : Differentiable ℝ u) (x : Gas n) (i : Idx n) :
    grad (fun y : Gas n => u (y ∘ e)) x i = grad u (x ∘ e) (e.symm i) := by
  let L : Gas n →L[ℝ] Gas n := ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (e j) : (Idx n → V) →L[ℝ] V)
  have hL : ∀ y : Gas n, L y = y ∘ e := fun _ => rfl
  have hd : fderiv ℝ (fun y : Gas n => u (y ∘ e)) x = (fderiv ℝ u (x ∘ e)).comp L := by
    have h1 : HasFDerivAt u (fderiv ℝ u (x ∘ e)) (L x) := (hu (x ∘ e)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Gas n => u (y ∘ e))
        ((fderiv ℝ u (x ∘ e)).comp L) x := h1.comp x L.hasFDerivAt
    exact h2.fderiv
  have key : ∀ s : V, fderiv ℝ (fun y : Gas n => u (y ∘ e)) x (Pi.single i s) =
      fderiv ℝ u (x ∘ e) (Pi.single (e.symm i) s) := by
    intro s
    rw [hd, ContinuousLinearMap.comp_apply, hL, pg_single]
  first
    | (simp only [grad, key]; done)
    | (unfold grad
       congr 1
       funext k
       exact key _)

private theorem pg_rotation {n : ℕ} (e : Equiv.Perm (Idx n)) {u : Field n}
    (hu : Differentiable ℝ u) (i j : Idx n) (x : Gas n) :
    rotation (fun y : Gas n => u (y ∘ e)) i j x =
      rotation u (e.symm i) (e.symm j) (x ∘ e) := by
  simp only [rotation, pg_grad e hu, Function.comp_apply, Equiv.apply_symm_apply]

private theorem pg_emb {n : ℕ} (e : Equiv.Perm (Idx n)) :
    MeasurableEmbedding (fun v : Gas n => v ∘ e) := by
  have hm : ∀ s : Equiv.Perm (Idx n), Measurable (fun v : Gas n => v ∘ s) :=
    fun s => (gas_permute s).measurable
  let E : Gas n ≃ᵐ Gas n :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := fun v => by
        funext i
        exact congrArg v (e.apply_symm_apply i)
      right_inv := fun v => by
        funext i
        exact congrArg v (e.symm_apply_apply i)
      measurable_toFun := hm e
      measurable_invFun := hm e.symm }
  exact E.measurableEmbedding

private theorem pg_norm {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    (e : Equiv.Perm (Idx n)) (q : Gas n → W) :
    eLpNorm (fun x : Gas n => q (x ∘ e)) 2 (πN n) = eLpNorm q 2 (πN n) := by
  have h : eLpNorm q 2 (Measure.map (fun v : Gas n => v ∘ e) (πN n)) =
      eLpNorm (q ∘ fun v : Gas n => v ∘ e) 2 (πN n) :=
    (pg_emb e).eLpNorm_map_measure
  rw [(gas_permute e).map_eq] at h
  exact h.symm

theorem permute_graph {n : ℕ} (e : Equiv.Perm (Idx n)) {f : Field n} {g : Flux n}
    (hg : InGraph f g) :
    InGraph (fun x => f (x ∘ e))
      (fun i j x => g (e.symm i) (e.symm j) (x ∘ e)) := by
  obtain ⟨hf, hG, u, hu, h1, h2⟩ := hg
  have hP := gas_permute e
  refine ⟨hf.comp_measurePreserving hP,
    fun i j => (hG (e.symm i) (e.symm j)).comp_measurePreserving hP,
    fun k x => u k (x ∘ e), fun k => pg_smooth e (hu k), ?_, ?_⟩
  · refine h1.congr fun k => ?_
    exact (pg_norm e (u k - f)).symm
  · intro i j
    refine (h2 (e.symm i) (e.symm j)).congr fun k => ?_
    have hd : Differentiable ℝ (u k) := (hu k).differentiable (by simp)
    have hr : (rotation (fun x : Gas n => u k (x ∘ e)) i j -
          fun x : Gas n => g (e.symm i) (e.symm j) (x ∘ e)) =
        fun x : Gas n =>
          (rotation (u k) (e.symm i) (e.symm j) - g (e.symm i) (e.symm j)) (x ∘ e) := by
      funext x
      exact congrArg (fun z : V => z - g (e.symm i) (e.symm j) (x ∘ e))
        (pg_rotation e hd i j x)
    have hn := pg_norm e (rotation (u k) (e.symm i) (e.symm j) - g (e.symm i) (e.symm j))
    exact hn.symm.trans (congrArg (fun q : Gas n → V => eLpNorm q 2 (πN n)) hr.symm)

end Landau
