-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelProduct
public import Landau.MarkMaskSmooth
public import Landau.TurnDerivative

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

private lemma rotation_swap_pair (w : Field n) (i j : Idx n) (x : Gas n) :
    rotation w i j x = rotation w j i x := by
  have hneg (a b : V) : cross (-a) (-b) = cross a b := by
    have h (y z : Fin 3 → ℝ) : (-y) ⨯₃ (-z) = y ⨯₃ z := by
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact congrArg (WithLp.toLp 2) (h a.ofLp b.ofLp)
  unfold rotation
  rw [← neg_sub (x j) (x i), ← neg_sub (grad w x j) (grad w x i), hneg]

private lemma mask_prod_differentiable (hc : MarkCut L ψ) (S : Finset (Idx n)) :
    Differentiable ℝ (fun v : Gas n => ∏ a ∈ S, ψ (‖v a‖^2)) := by
  have heq : (fun v : Gas n => ∏ a ∈ S, ψ (‖v a‖^2)) = slowMask ψ Sᶜ := by
    funext v
    simp [slowMask]
  rw [heq]
  exact (slow_smooth hc Sᶜ).differentiable (by simp)

private lemma rotation_zero_of_turn_invariant (hu : Differentiable ℝ u)
    (i j : Idx n) (x : Gas n)
    (hfix : ∀ (a : Fin 3) (t : ℝ), u (turn i j a t x) = u x) :
    rotation u i j x = 0 := by
  ext a
  have hcomp := (hu (turn i j a 0 x)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (turn_speed i j a x)
  have hd : HasDerivAt (fun t : ℝ => u (turn i j a t x))
      (rotation u i j x a) 0 := by
    simpa only [Function.comp_def, turn_zero, rotation_speed] using hcomp
  have heq : (fun t : ℝ => u (turn i j a t x)) = (fun _ : ℝ => u x) := by
    funext t
    exact hfix a t
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (u x))

private lemma rotation_mask_prod_zero (hc : MarkCut L ψ) (S : Finset (Idx n))
    (i j : Idx n) (hi : i ∉ S) (hj : j ∉ S) (x : Gas n) :
    rotation (fun v => ∏ a ∈ S, ψ (‖v a‖^2)) i j x = 0 := by
  apply rotation_zero_of_turn_invariant (mask_prod_differentiable hc S) i j x
  intro b t
  refine Finset.prod_congr rfl ?_
  intro a ha
  have hai : a ≠ i := by
    rintro rfl
    exact hi ha
  have haj : a ≠ j := by
    rintro rfl
    exact hj ha
  have hturn : turn i j b t x a = x a := by
    simp [turn, pushPair, Pi.single_apply, hai, haj, hai.symm, haj.symm]
  rw [hturn]

theorem slow_product_rule (hc : MarkCut L ψ) (i j : Idx n) (hij : i ≠ j)
    (hi : i ∈ Aᶜ) (hj : j ∈ Aᶜ) (x : Gas n) :
    rotation (slowMask ψ A) i j x =
      (∏ k ∈ Aᶜ.erase i, ψ (‖x k‖^2)) • rotation (fun v => ψ (‖v i‖^2)) i j x +
      (∏ k ∈ Aᶜ.erase j, ψ (‖x k‖^2)) • rotation (fun v => ψ (‖v j‖^2)) j i x := by
  let S := (Aᶜ.erase i).erase j
  let p : Idx n → Field n := fun a v => ψ (‖v a‖^2)
  let q : Field n := fun v => ∏ a ∈ S, p a v
  have hd (a : Idx n) : Differentiable ℝ (p a) := by
    simpa only [p, Finset.prod_singleton] using
      mask_prod_differentiable hc ({a} : Finset (Idx n))
  have hq : Differentiable ℝ q :=
    mask_prod_differentiable hc S
  have hiS : i ∉ S := by
    simp [S]
  have hjS : j ∉ S := by
    simp [S]
  have hq0 : rotation q i j x = 0 :=
    rotation_mask_prod_zero hc S i j hiS hjS x
  have hj' : j ∈ Aᶜ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hi' : i ∈ Aᶜ.erase j :=
    Finset.mem_erase.mpr ⟨hij, hi⟩
  have hS : (Aᶜ.erase j).erase i = S := by
    ext a
    simp only [S, Finset.mem_erase]
    tauto
  have he_i (v : Gas n) :
      (∏ a ∈ Aᶜ.erase i, p a v) = p j v * q v := by
    exact (Finset.mul_prod_erase (Aᶜ.erase i) (fun a => p a v) hj').symm
  have he_j (v : Gas n) :
      (∏ a ∈ Aᶜ.erase j, p a v) = p i v * q v := by
    rw [← Finset.mul_prod_erase (Aᶜ.erase j) (fun a => p a v) hi', hS]
  have hmask : slowMask ψ A = fun v => p i v * (p j v * q v) := by
    funext v
    rw [← he_i v]
    exact (Finset.mul_prod_erase Aᶜ (fun a => p a v) hi).symm
  have hinner : Differentiable ℝ (fun v => p j v * q v) :=
    (hd j).mul hq
  change rotation (slowMask ψ A) i j x =
    (∏ a ∈ Aᶜ.erase i, p a x) • rotation (p i) i j x +
    (∏ a ∈ Aᶜ.erase j, p a x) • rotation (p j) j i x
  rw [hmask, he_i x, he_j x, rotation_product (hd i) hinner i j x,
    rotation_product (hd j) hq i j x, hq0, smul_zero, add_zero,
    smul_smul, rotation_swap_pair (p j) j i x]

end Peel

end Landau
