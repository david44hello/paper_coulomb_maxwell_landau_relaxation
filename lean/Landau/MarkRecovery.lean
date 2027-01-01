-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkGraph
public import Landau.MarkDReal
public import Landau.MarkRoot
public import Landau.RegularRecovery
public import Landau.GraphNorm
public import Landau.RegularLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ} {γ : ℝ} {F : Field n}

theorem mark_finite_cost (hg : γ ≤ 0) {u : Field n} (hu : ContDiff ℝ ∞ u) :
    regularCost γ 1 (rotation u) ≠ ⊤ := by
  have hb : regularCost γ 1 (rotation u) ≤ cost 0 (rotation u) := by
    unfold regularCost cost
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => lintegral_mono fun x => ?_) bot_le
    apply mul_le_mul_of_nonneg_right _ bot_le
    simp only [pairWeight, zero_div, ENNReal.rpow_zero]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_left (sq_nonneg _)) (by linarith : γ/2 ≤ 0))).trans_eq ENNReal.ofReal_one
  exact ne_top_of_le_ne_top (rotation_cost (fun i j => shell_bounded (rotation_cont hu i j) 2)) hb

theorem mark_recovery (hg : γ ≤ 0) (hf : Density (πN n) F) {d : ℝ} (hd : atCost γ F d) :
    ∃ (w : ℕ → Field n) (b : ℕ → ℝ) (D : ℝ), D ≤ Count n * d ∧
      (∀ k, ContDiff ℝ ∞ (w k) ∧ (∀ x, 0 < w k x) ∧ Density (πN n) (squareData (w k)) ∧
        FiniteH (πN n) (squareData (w k)) ∧ markD γ (rotation (w k)) ≤ b k) ∧
      (∀ᵐ x ∂πN n, Tendsto (fun k => squareData (w k) x) atTop (𝓝 (F x))) ∧
      Tendsto b atTop (𝓝 D) := by
  obtain ⟨g,hg',hbound⟩ := charge_graph hg hd
  obtain ⟨hm,hg2,u,hu,conv,dr⟩ := hg'
  let ε : ℕ → ℝ := fun k => ((k:ℝ)+1)⁻¹
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmass := norm_tendsto hf u hu hm conv ε he
  have hcost := regular_cost_convergence (by norm_num : (0:ℝ) < 1) γ u hu hg2 dr
  obtain ⟨s,hs,hconv⟩ := density_converges hf u conv ε he hmass
  let q k := regularDensity (u (s k)) (ε (s k))
  let w k := fun x => √(q k x)
  let c k := normalizer (u (s k)) (ε (s k))
  let b k := Count n * (c k)⁻¹ * (regularCost γ 1 (rotation (u (s k)))).toReal
  have hc k : 0 < c k := (normal_data (hu (s k)) (hε _)).1
  have hw k := root_regular (hu (s k)) (hε _) (hc k)
  have hwq k : squareData (w k) = q k := by
    funext x
    exact Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp ((hw k).2.1 x)))
  have hN := count_pos n
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  refine ⟨w,b,Count n * (regularCost γ 1 g).toReal,?_,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ hN.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hd.1)
  · intro k
    obtain ⟨_,hdq,hh⟩ := normal_data (hu (s k)) (hε _)
    rw [hwq k]
    refine ⟨(hw k).1,(hw k).2.1,hdq,hh,?_⟩
    have h := (markd_real γ (hw k).1).2.trans
      (mul_le_mul_of_nonneg_left (mark_root_cost γ (hu (s k)) (hε _) (hc k)) bot_le)
    have h0 := hc k
    have hb : 0 ≤ b k := by unfold b; positivity
    refine (ENNReal.ofReal_le_ofReal_iff hb).mp (h.trans ?_)
    unfold b
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hN.le,
      ENNReal.ofReal_toReal (mark_finite_cost hg (hu (s k))),mul_assoc]
  · simp_rw [hwq]
    exact hconv
  · have hreal := (ENNReal.tendsto_toReal hfin).comp (hcost.comp hs.tendsto_atTop)
    have hc' : Tendsto c atTop (𝓝 1) := hmass.comp hs.tendsto_atTop
    simpa only [inv_one, mul_one, Function.comp_def, b] using
      (((hc'.inv₀ one_ne_zero).const_mul (Count n)).mul hreal)

end Landau
