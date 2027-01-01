-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private def shellPolyAlgebra (n : ℕ)
    (hmul : ∀ {p q : Field n}, Poly n p → Poly n q → Poly n (p*q)) :
    Subalgebra ℝ C(↥(shell n), ℝ) where
  carrier := {G | ∃ p : Field n, Poly n p ∧ ∀ z : shell n, G z = p z.val}
  zero_mem' := by
    exact ⟨fun _ => 0, Poly.term (Hom.constant 0), fun _ => rfl⟩
  one_mem' := by
    exact ⟨fun _ => 1, Poly.term (Hom.constant 1), fun _ => rfl⟩
  add_mem' := by
    rintro G H ⟨p, hp, hG⟩ ⟨q, hq, hH⟩
    refine ⟨p + q, Poly.add hp hq, ?_⟩
    intro z
    change G z + H z = p z.val + q z.val
    rw [hG z, hH z]
  mul_mem' := by
    rintro G H ⟨p, hp, hG⟩ ⟨q, hq, hH⟩
    refine ⟨p * q, hmul hp hq, ?_⟩
    intro z
    change G z * H z = p z.val * q z.val
    rw [hG z, hH z]
  algebraMap_mem' := by
    intro r
    refine ⟨fun _ => r, Poly.term (Hom.constant r), ?_⟩
    intro z
    simp [Algebra.algebraMap_eq_smul_one]

private theorem shellPoly_separates
    (hmul : ∀ {p q : Field n}, Poly n p → Poly n q → Poly n (p*q))
    (hsm : ∀ {p : Field n}, Poly n p → ContDiff ℝ ∞ p) :
    (shellPolyAlgebra n hmul).SeparatesPoints := by
  intro x y hxy
  have hcoord : ∃ i : Idx n, ∃ k : Fin 3, x.val i k ≠ y.val i k := by
    by_contra! h
    apply hxy
    apply Subtype.ext
    funext i
    ext k
    exact h i k
  obtain ⟨i, k, hik⟩ := hcoord
  let L : LinearForm n :=
    LinearMap.toContinuousLinearMap {
      toFun := fun v => v i k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p : Field n := fun v => L v * 1
  have hp : Poly n p := Poly.term (Hom.step L (Hom.constant 1))
  let P : C(↥(shell n), ℝ) :=
    ⟨fun z => p z.val, (hsm hp).continuous.comp continuous_subtype_val⟩
  have hP : P ∈ shellPolyAlgebra n hmul := by
    exact ⟨p, hp, fun _ => rfl⟩
  have hne : P x ≠ P y := by
    change x.val i k * 1 ≠ y.val i k * 1
    simpa only [mul_one] using hik
  refine ⟨⇑P, ?_, hne⟩
  first
  | exact ⟨P, hP, rfl⟩
  | exact ⟨⟨P, hP⟩, rfl⟩

open ContinuousMap in
theorem approximate (hmul : ∀ {p q : Field n}, Poly n p → Poly n q → Poly n (p*q))
    (hsm : ∀ {p : Field n}, Poly n p → ContDiff ℝ ∞ p)
    (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Field n, Poly n p ∧ ∀ x ∈ shell n, |f x - p x| < ε := by
  letI : CompactSpace (↥(shell n)) :=
    isCompact_iff_compactSpace.mp (shell_compact n)
  let A : Subalgebra ℝ C(↥(shell n), ℝ) := shellPolyAlgebra n hmul
  let F : C(↥(shell n), ℝ) :=
    ⟨fun z => f z.val, hf.comp continuous_subtype_val⟩
  have hsep : A.SeparatesPoints := shellPoly_separates hmul hsm
  have htop : A.topologicalClosure = ⊤ :=
    subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : F ∈ closure (A : Set C(↥(shell n), ℝ)) := by
    change F ∈ A.topologicalClosure
    rw [htop]
    simp
  obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.mp hmem ε he
  rw [dist_eq_norm] at hdist
  change ∃ p : Field n, Poly n p ∧ ∀ z : shell n, G z = p z.val at hG
  obtain ⟨p, hp, hGp⟩ := hG
  refine ⟨p, hp, ?_⟩
  intro x hx
  let z : shell n := ⟨x, hx⟩
  have hb := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - G) z) hdist
  change ‖f x - G z‖ < ε at hb
  rw [Real.norm_eq_abs, hGp z] at hb
  exact hb

end Harmonics

end Landau
