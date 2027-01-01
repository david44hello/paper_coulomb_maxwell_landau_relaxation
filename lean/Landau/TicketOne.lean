-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRewards
public import Landau.PeelLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma singleton_eval_volume {ι : Type} [Fintype ι]
    (j : ι) (hj : ∀ l : ι, l = j) :
    Measure.map (fun a : ι → V => a j) volume = (volume : Measure V) := by
  classical
  have huniv : (Finset.univ : Finset ι) = {j} := by
    ext l
    simp [hj l]
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  have hpre : (fun a : ι → V => a j) ⁻¹' s =
      Set.univ.pi (fun _ : ι => s) := by
    ext a
    change a j ∈ s ↔ ∀ l ∈ (Set.univ : Set ι), a l ∈ s
    constructor
    · intro ha l _
      rw [hj l]
      exact ha
    · intro ha
      exact ha j (Set.mem_univ j)
  rw [hpre]
  change Measure.pi (fun _ : ι => (volume : Measure V))
    (Set.univ.pi (fun _ : ι => s)) = volume s
  rw [Measure.pi_pi, huniv, Finset.prod_singleton]

theorem projected_one (hs : ProjectionLaw) (i : Idx 5) (f : V → ℝ)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f volume) :
    (∫ y : Gas 5, f (y i) ∂πN 5) ≤ exp (base 7 6 3) * (∫ w : V, f w) := by
  by_cases hg : Integrable (fun y : Gas 5 => f (y i)) (πN 5)
  · let A : Finset (Idx 5) := {i}
    have hA : A.card = 1 := by simp [A]
    have hmem : i ∈ A := by simp [A]
    let j : ↥A := ⟨i, hmem⟩
    have hj : ∀ l : ↥A, l = j := by
      intro l
      apply Subtype.ext
      exact Finset.mem_singleton.mp l.property
    obtain ⟨r⟩ := make_frame (A := A) (k := 4) (by norm_num [hA])
    obtain ⟨ν, hν⟩ := hs (show 2 ≤ (4 : ℕ) by decide) r
    have hm : Measurable (fun y : Gas 5 => f (y i)) :=
      hf.comp (measurable_pi_apply i)
    obtain ⟨ha, he⟩ := hν.formula (fun y => f (y i)) hm hg
    have havg : avg r (fun y => f (y i)) = fun a : Data A => f (a j) := by
      letI : IsProbabilityMeasure (πN 4) := gas_probability 4
      funext a
      have hfill (y : Gas 4) : fill r a y i = a j :=
        congrFun (r.read_fill a y) j
      simp [avg, hfill]
    rw [havg] at ha he
    obtain ⟨hd, heq⟩ := hν.density ha
    have hup (a : Data A) : reference 4 a ≤ exp (base 7 6 3) := by
      have h := ref_upper r a
      norm_num [Count, hA] at h
      exact h
    have hej : Measurable (fun a : Data A => a j) :=
      measurable_pi_apply j
    have heval : Measure.map (fun a : Data A => a j) volume =
        (volume : Measure V) :=
      singleton_eval_volume j hj
    have hi' : Integrable f (Measure.map (fun a : Data A => a j) volume) := by
      rw [heval]
      exact hi
    have hu : Integrable (fun a : Data A => f (a j)) volume :=
      (integrable_map_measure hi'.aestronglyMeasurable hej.aemeasurable).mp hi'
    have hint := integral_map hej.aemeasurable hi'.aestronglyMeasurable
    rw [heval] at hint
    calc
      (∫ y : Gas 5, f (y i) ∂πN 5) =
          ∫ a : Data A, reference 4 a * f (a j) := he.trans heq.symm
      _ ≤ ∫ a : Data A, exp (base 7 6 3) * f (a j) :=
        integral_mono hd (hu.const_mul (exp (base 7 6 3)))
          (fun a => mul_le_mul_of_nonneg_right (hup a) (hp (a j)))
      _ = exp (base 7 6 3) * (∫ w : V, f w) := by
        rw [integral_const_mul, ← hint]
  · rw [integral_undef hg]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg hp)

end Peel

end Landau
