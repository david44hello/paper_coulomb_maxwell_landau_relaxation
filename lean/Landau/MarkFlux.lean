-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels
public import Landau.RadialDirection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma mark_line_speed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

private lemma mark_radial_line {n : ℕ} {φ : ℝ → ℝ}
    (hc : Differentiable ℝ φ) (x y : Gas n) (i : Idx n) :
    HasDerivAt (fun t : ℝ => φ (‖(x + t • y) i‖ ^ 2))
      (deriv φ (‖x i‖ ^ 2) * (2 * inner ℝ (x i) (y i))) 0 := by
  have hs : HasDerivAt (fun t : ℝ => ‖x i + t • y i‖ ^ 2)
      (2 * inner ℝ (x i) (y i)) 0 := by
    simpa [real_inner_comm] using (mark_line_speed (x i) (y i)).norm_sq
  have hd := (hc (‖x i + (0 : ℝ) • y i‖ ^ 2)).hasDerivAt
  simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, zero_smul, add_zero]
    using hd.comp (0 : ℝ) hs

private lemma mark_radial_fderiv {n : ℕ} {φ : ℝ → ℝ}
    (hc : Differentiable ℝ φ) (x y : Gas n) (i : Idx n) :
    fderiv ℝ (fun v : Gas n => φ (‖v i‖ ^ 2)) x y =
      deriv φ (‖x i‖ ^ 2) * (2 * inner ℝ (x i) (y i)) := by
  have hev : Differentiable ℝ (fun v : Gas n => v i) := by
    fun_prop
  have hf : Differentiable ℝ (fun v : Gas n => φ (‖v i‖ ^ 2)) :=
    hc.comp (hev.norm_sq (𝕜 := ℝ))
  have hline : HasDerivAt (fun t : ℝ => φ (‖(x + t • y) i‖ ^ 2))
      (fderiv ℝ (fun v : Gas n => φ (‖v i‖ ^ 2)) x y) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (hf (x + (0 : ℝ) • y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (mark_line_speed x y)
  exact hline.unique (mark_radial_line hc x y i)

private lemma mark_inner_coords (v w : V) :
    inner ℝ v w = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
  change (∑ a : Fin 3, w a * v a) = _
  simp [Fin.sum_univ_succ, add_assoc]

private lemma mark_cross_coords (v w : V) :
    cross v w 0 = v 1 * w 2 - v 2 * w 1 ∧
    cross v w 1 = v 2 * w 0 - v 0 * w 2 ∧
    cross v w 2 = v 0 * w 1 - v 1 * w 0 := by
  exact ⟨rfl, rfl, rfl⟩

private lemma mark_axis_coord (k a : Fin 3) :
    axis k a = if a = k then 1 else 0 := by
  change (Pi.single k (1 : ℝ) : Fin 3 → ℝ) a = _
  by_cases h : a = k
  · subst a
    simp
  · rw [Pi.single_eq_of_ne h, if_neg h]

private lemma mark_sub_coord (v w : V) (a : Fin 3) :
    (v - w) a = v a - w a := by
  rfl

private lemma mark_cross_pairing (k : Fin 3) (v w : V) :
    inner ℝ v (cross (axis k) (v - w)) = cross v w k ∧
    inner ℝ w (cross (axis k) (v - w)) = cross v w k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> constructor <;>
    simp [mark_inner_coords, mark_cross_coords, mark_axis_coord, mark_sub_coord] <;>
    ring

private lemma mark_cross_self (v : V) (k : Fin 3) :
    cross v v k = 0 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;>
    simp only [mark_cross_coords] <;> ring

theorem slow_derivative_single {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (i j : Idx n) (k : Fin 3) (x : Gas n) :
    along (pairDirection i j k) (fun v => ψ (‖v i‖^2)) x =
      2 * deriv ψ (‖x i‖^2) * cross (x i) (x j) k := by
  by_cases hij : i = j
  · subst j
    simp [along, pairDirection, pushPair, mark_cross_self]
  · have hψ : Differentiable ℝ ψ := hc.smooth.differentiable (by simp)
    have hdir : pairDirection i j k x i = cross (axis k) (x i - x j) := by
      simp [pairDirection, pushPair, hij, Ne.symm hij]
    unfold along
    rw [mark_radial_fderiv hψ x (pairDirection i j k x) i, hdir,
      (mark_cross_pairing k (x i) (x j)).1]
    ring

end Landau
