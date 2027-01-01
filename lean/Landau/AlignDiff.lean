-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Align

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
open Submodule
variable {n : ℕ}

def chartRow (x : Row n) := {y | -x-y ≠ 0}

theorem open_chartRow (x : Row n) : IsOpen (chartRow x) :=
  isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const

theorem mem_chartRow {x : Row n} (hx : ‖x‖ = 1) : x ∈ chartRow x := by
  change -x - x ≠ 0
  intro h
  have h1 : x + x = 0 := by rw [← neg_eq_zero]; simpa [sub_eq_add_neg] using h
  have hm : ‖x+x‖ = 2 := by rw [← two_smul ℝ,norm_smul,hx]; norm_num
  rw [h1,norm_zero] at hm
  norm_num at hm

theorem align_smooth (x : Row n) :
    ContDiffOn ℝ ∞ (fun p : Row n × Row n => align x p.1 p.2)
      (chartRow x ×ˢ univ) := by
  let r := (ℝ ∙ x)ᗮ.reflection
  let a : Row n × Row n → Row n := fun p => -x - p.1
  let b : Row n × Row n → Row n := fun p => r p.2
  have ha : ContDiff ℝ ∞ a := contDiff_const.sub contDiff_fst
  have hb : ContDiff ℝ ∞ b := r.toContinuousLinearEquiv.contDiff.comp contDiff_snd
  have hn : ∀ p ∈ chartRow x ×ˢ (univ : Set (Row n)), inner ℝ (a p) (a p) ≠ 0 := by
    intro p hp
    exact inner_self_ne_zero.mpr hp.1
  have h := ((ha.inner ℝ hb).contDiffOn.div (ha.inner ℝ ha).contDiffOn hn).smul ha.contDiffOn
  have he : (fun p : Row n × Row n => align x p.1 p.2) =
      fun p => -(((inner ℝ (a p) (b p) / inner ℝ (a p) (a p)) • a p +
        (inner ℝ (a p) (b p) / inner ℝ (a p) (a p)) • a p) - b p) := by
    funext p
    unfold align
    rw [LinearIsometryEquiv.trans_apply, reflection_orthogonal_apply,
      reflection_singleton_apply,two_smul,real_inner_self_eq_norm_sq]
    rfl
  rw [he]
  exact ((h.add h).sub hb.contDiffOn).neg

end Landau
