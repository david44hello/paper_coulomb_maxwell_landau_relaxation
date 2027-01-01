-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FieldDual
public import Landau.TopRadial
public import Landau.TopComponent
public import Landau.TopMixed
public import Landau.TopNorm
public import Landau.TopShape
public import Landau.TopStrict
public import Landau.TopValue
public import Landau.DivLower
public import Landau.HardyBand

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {x : Gas n}

theorem top_eq (x : Gas n) :
    topSquare x = 3*Count n*(1-collinearity x) := by
  have hm := count_pos n
  rw [← top_value]
  field_simp
  <;> ring

theorem patch_simple (hx : x ∈ shell n) (h : collinearity x ≤ 1/10) :
    energy x < 2 * topSquare x := by
  rw [hx.1,top_eq x]
  nlinarith only [mul_le_mul_of_nonneg_left h (count_pos n).le,count_pos n]

theorem patch_zero {δ ε : ℝ} {χ : ℝ → ℝ} (hc : Cutoff δ χ)
    (hx : x ∈ shell n) (h : 1/10 < collinearity x) :
    ∀ᶠ t in 𝓝 (topSquare x), lineWeight (Count n) ε χ t = 0 := by
  have h₁ := collinearity_lt_one hx
  have hc' : Continuous (fun t : ℝ => 1 - t/(3*Count n)) := by fun_prop
  rw [← top_value] at h h₁
  have hv := (hc'.tendsto (topSquare x)).eventually (Ioo_mem_nhds h h₁)
  filter_upwards [hv] with t ht
  simp only [lineWeight,hc.2.2.2.2.2 _ (Ioo_subset_Icc_self ht),zero_div,neg_zero]

theorem scatter_trace_sum (hx : x ∈ shell n) (A : Principal x)
    (hh : ∀ z : Gas n, secondAlong topSquare x z = 2 * (component (A.e 0) z +
      mixed x z (A.e 0) (A.e 1) ^ 2 / (A.L - A.B) +
      mixed x z (A.e 0) (A.e 2) ^ 2 / (A.L - A.C))) :
    centeredTrace topSquare x A.e =
      2*((Count n-1) + (A.L+A.B)/(A.L-A.B) + (A.L+A.C)/(A.L-A.C)) := by
  unfold centeredTrace
  simp only [hh,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div]
  rw [step_component A.e A.ortho,step_mixed hx A.e A.ortho 1 (by decide),
    step_mixed hx A.e A.ortho 2 (by decide),A.val₀,A.val₁,A.val₂]

theorem div_minor {u : ℝ} (hx : x ∈ shell n) (A : Principal x)
    (hL : A.L = 3*Count n*(1-u)) :
    A.L/Count n = 3*(1-u) ∧ A.B/Count n ∈ Icc (0:ℝ) (3*u) ∧
      A.C/Count n ∈ Icc (0:ℝ) (3*u) := by
  have hm := count_pos n
  have hbc := remaining_trace hx A hL
  have hb := A.sorted.1.trans A.sorted.2.1
  have hc := A.sorted.1
  refine ⟨(div_eq_iff hm.ne').2 (by rw [hL]; ring), ⟨div_nonneg hb hm.le,
    (div_le_iff₀ hm).2 ?_⟩, ⟨div_nonneg hc hm.le, (div_le_iff₀ hm).2 ?_⟩⟩ <;>
    linarith only [hbc,hb,hc]

end Landau
