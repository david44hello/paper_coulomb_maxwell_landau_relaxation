-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open Submodule
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- Rotate a chosen unit vector to a nearby one by two plane reflections. -/
def align (x y : Row n) : Row n ≃ₗᵢ[ℝ] Row n :=
  (ℝ ∙ x)ᗮ.reflection.trans (ℝ ∙ (-x-y))ᗮ.reflection

theorem align_eq (x y z : Row n) (hz : inner ℝ x z = 0) :
    align x y z = z - ((2 * inner ℝ y z) / ‖x+y‖^2) • (x+y) := by
  have hr : (ℝ ∙ x)ᗮ.reflection z = z :=
    (reflection_eq_self_iff _).mpr (mem_orthogonal_singleton_iff_inner_right.mpr hz)
  have hxy : -x-y = -(x+y) := by abel
  unfold align
  rw [LinearIsometryEquiv.trans_apply, hr, reflection_orthogonal_apply,
    reflection_singleton_apply, hxy, norm_neg, inner_neg_left, inner_add_left, hz, zero_add]
  simp only [neg_div, neg_smul,smul_neg,neg_neg]
  rw [two_smul, mul_div_assoc, ← two_smul ℝ, mul_smul]
  abel_nf
  exact add_comm _ _

theorem align_self {x y : Row n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    align x y x = y := by
  unfold align
  rw [LinearIsometryEquiv.trans_apply,reflection_orthogonalComplement_singleton_eq_neg]
  exact reflection_sub (by rw [norm_neg,hx,hy])

theorem align_fix {x y z : Row n} (hx : inner ℝ x z = 0) (hy : inner ℝ y z = 0) :
    align x y z = z := by
  rw [align_eq x y z hx,hy,mul_zero,zero_div,zero_smul,sub_zero]

theorem align_center {x y : Row n} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (z : Row n) :
    ∑ i, align x y z i = ∑ i, z i := by
  let e : Row n := WithLp.toLp 2 (fun _ => 1)
  have he (v : Row n) : inner ℝ v e = ∑ i, v i := by
    simp [PiLp.inner_apply, e, RCLike.inner_apply]
  have hfix : align x y e = e := align_fix ((he _).trans hx) ((he _).trans hy)
  rw [← he,← he]
  calc
    _ = inner ℝ (align x y z) (align x y e) := by rw [hfix]
    _ = _ := (align x y).inner_map_map z e

theorem align_velocity {x z a : Row n} {y : ℝ → Row n} (hx : ‖x‖ = 1)
    (hz : inner ℝ x z = 0) (hy : y 0 = x) (hdy : HasDerivAt y a 0) :
    HasDerivAt (fun t => align x (y t) z) (-(inner ℝ a z) • x) 0 := by
  have hs : HasDerivAt (fun t => x + y t) a 0 := hdy.const_add _
  have hd := hs.norm_sq
  have hn : ‖x + y 0‖^2 = 4 := by
    rw [hy,← two_smul ℝ,norm_smul,hx]
    norm_num
  have hi := (hdy.inner ℝ (hasDerivAt_const (0 : ℝ) z)).const_mul 2
  have hder := ((hi.div hd (by rw [hn]; norm_num)).smul hs).const_sub z
  simp only [fun t => align_eq x (y t) z hz]
  convert hder using 1
  simp only [Pi.div_apply]
  rw [hn,hy,hz,inner_zero_right]
  simp only [mul_zero,zero_div,zero_smul]
  module

end Landau
