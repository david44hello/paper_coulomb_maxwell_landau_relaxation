-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowSmooth
public import Landau.AlignDiff

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem direction_chart {L : List (Row n)} {x a : Row n} (hx : x ∈ rowSphere L)
    (hc : ∑ i, a i = 0) (hn : inner ℝ a x = 0) (ha : ∀ y ∈ L, inner ℝ a y = 0) (t : ℝ) :
    direction L (x + t • a) ∈ chartRow x := by
  have hcenter : centerRow (x + t • a) = x + t • a := by
    have hsum : (∑ i, (x + t • a) i) = 0 := by
      change (∑ i, (x i + t * a i)) = 0
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hx.2.1,hc,mul_zero,add_zero]
    ext i
    change (x + t • a) i - (∑ j, (x + t • a) j) / Count n = (x + t • a) i
    rw [hsum,zero_div,sub_zero]
  have hr : remaining L (x + t • a) = x + t • a := by
    let f := fun z : Row n => inner ℝ z (x + t • a) • z
    have h : L.map f = L.map (fun _ => (0 : Row n)) := by
      apply List.map_congr_left
      intro z hz
      unfold f
      have hza : inner ℝ z a = 0 := by rw [real_inner_comm]; exact ha z hz
      rw [inner_add_right,inner_smul_right,hx.2.2 z hz,hza,
        mul_zero,add_zero,zero_smul]
    unfold remaining
    rw [hcenter]
    change x + t • a - (L.map f).sum = _
    rw [h]
    simp
  have hnon : 0 ≤ inner ℝ (direction L (x + t • a)) x := by
    rw [direction,hr,real_inner_smul_left,inner_add_left,real_inner_smul_left,hn,
      mul_zero,add_zero,real_inner_self_eq_norm_sq]
    positivity
  intro hneg
  rw [← sub_eq_zero.mp hneg,inner_neg_left,real_inner_self_eq_norm_sq,hx.1] at hnon
  norm_num at hnon

theorem align_start {x z : Row n} (hz : inner ℝ x z = 0) :
    align x x z = z := align_fix hz hz

theorem align_path {x : Row n} {y : ℝ → Row n} (hy : ContDiff ℝ 1 y)
    (hc : ∀ t, y t ∈ chartRow x) :
    ContDiff ℝ 1 (fun p : ℝ × Row n => align x (y p.1) p.2) := by
  have h := (align_smooth x).of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hg : ContDiff ℝ 1 (fun p : ℝ × Row n => (y p.1,p.2)) :=
    (hy.comp contDiff_fst).prodMk contDiff_snd
  have h' := h.comp (s := univ) hg.contDiffOn (fun _ _ => ⟨hc _,mem_univ _⟩)
  have result := contDiffOn_univ.mp h'
  unfold Function.comp at result
  exact result

end Landau
