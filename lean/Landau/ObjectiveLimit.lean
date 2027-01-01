-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Resolvent
public import Landau.GraphLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma objective_triangle {n : ℕ} {a b c : Field n}
    (ha : MemLp a 2 (πN n)) (hb : MemLp b 2 (πN n)) (hc : MemLp c 2 (πN n)) :
    eLpNorm (a - c) 2 (πN n) ≤ eLpNorm (a - b) 2 (πN n) + eLpNorm (b - c) 2 (πN n) := by
  have hab := (ha.sub hb).aestronglyMeasurable
  have hbc := (hb.sub hc).aestronglyMeasurable
  have hone : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsplit : a - c = (a - b) + (b - c) := (sub_add_sub_cancel a b c).symm
  rw [hsplit]
  first
    | exact eLpNorm_add_le hone
    | exact eLpNorm_add_le hab hbc hone

private lemma objective_distance_limit {n : ℕ} {f : Field n}
    (hf : MemLp f 2 (πN n)) {u : ℕ → Field n} {v : Field n}
    (hu : ∀ k, MemLp (u k) 2 (πN n)) (hv : MemLp v 2 (πN n))
    (ht : Tendsto (fun k => eLpNorm (u k - v) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u k - f) 2 (πN n) ^ 2) atTop
      (𝓝 (eLpNorm (v - f) 2 (πN n) ^ 2)) := by
  have hfin : eLpNorm (v - f) 2 (πN n) ≠ ⊤ := (hv.sub hf).eLpNorm_ne_top
  have hlow : Tendsto
      (fun k => eLpNorm (v - f) 2 (πN n) - eLpNorm (u k - v) 2 (πN n)) atTop
      (𝓝 (eLpNorm (v - f) 2 (πN n))) := by
    have hsub := ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := eLpNorm (v - f) 2 (πN n)) (f := (atTop : Filter ℕ)))
      ht (Or.inl hfin)
    rwa [tsub_zero] at hsub
  have hupp : Tendsto
      (fun k => eLpNorm (u k - v) 2 (πN n) + eLpNorm (v - f) 2 (πN n)) atTop
      (𝓝 (eLpNorm (v - f) 2 (πN n))) := by
    have hadd := ht.add
      (tendsto_const_nhds (x := eLpNorm (v - f) 2 (πN n)) (f := (atTop : Filter ℕ)))
    rwa [zero_add] at hadd
  have hmid : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop
      (𝓝 (eLpNorm (v - f) 2 (πN n))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun k => ?_) (fun k => ?_)
    · have hback := objective_triangle hv (hu k) hf
      rw [eLpNorm_sub_comm v (u k)] at hback
      exact tsub_le_iff_left.mpr hback
    · exact objective_triangle (hu k) hv hf
  exact ENNReal.Tendsto.pow hmid

theorem objective_limit {n : ℕ} {Q : Field n → ℝ≥0∞} {t : ℝ} {f : Field n}
    (hf : MemLp f 2 (πN n)) {u : ℕ → Field n} {v : Field n}
    (hu : ∀ k, MemLp (u k) 2 (πN n)) (hv : MemLp v 2 (πN n))
    (ht : Tendsto (fun k => eLpNorm (u k - v) 2 (πN n)) atTop (𝓝 0))
    (hq : Tendsto (fun k => Q (u k)) atTop (𝓝 (Q v))) :
    Tendsto (fun k => objective Q t f (u k)) atTop (𝓝 (objective Q t f v)) := by
  unfold objective
  exact (objective_distance_limit hf hu hv ht).add
    (ENNReal.Tendsto.const_mul hq (Or.inr ENNReal.ofReal_ne_top))

theorem objective_lower {n : ℕ} {Q : Field n → ℝ≥0∞} {t : ℝ} {f : Field n}
    (hf : MemLp f 2 (πN n)) {u : ℕ → Field n} {v : Field n}
    (hu : ∀ k, MemLp (u k) 2 (πN n)) (hv : MemLp v 2 (πN n))
    (ht : Tendsto (fun k => eLpNorm (u k - v) 2 (πN n)) atTop (𝓝 0))
    (hq : lscForm Q) :
    objective Q t f v ≤ liminf (fun k => objective Q t f (u k)) atTop := by
  have hdist : eLpNorm (v - f) 2 (πN n) ^ 2 =
      liminf (fun k => eLpNorm (u k - f) 2 (πN n) ^ 2) atTop :=
    (objective_distance_limit hf hu hv ht).liminf_eq.symm
  have hform : ENNReal.ofReal t * Q v ≤
      liminf (fun k => ENNReal.ofReal t * Q (u k)) atTop := by
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hq u v hu hv ht) _
  have hsum := ENNReal.le_liminf_add (f := (atTop : Filter ℕ))
    (fun k => eLpNorm (u k - f) 2 (πN n) ^ 2) (fun k => ENNReal.ofReal t * Q (u k))
  unfold objective
  exact (add_le_add hdist.le hform).trans hsum

end Landau
