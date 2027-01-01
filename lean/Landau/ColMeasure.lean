-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private def colUnit : {v : V // ‖v‖ = 1} :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩

private def colProjection {n : ℕ} (x : Gas n) (e : {v : V // ‖v‖ = 1}) : ℝ :=
  (∑ i, inner ℝ (x i) e.val ^ 2) / Count n

private theorem colProjection_le {n : ℕ} (x : Gas n)
    (e : {v : V // ‖v‖ = 1}) :
    colProjection x e ≤ energy x / Count n := by
  have hn : 0 < Count n := by
    unfold Count
    positivity
  unfold colProjection energy
  apply div_le_div_of_nonneg_right _ hn.le
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := abs_real_inner_le_norm (x i) e.val
  rw [e.property, mul_one] at hi
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

private theorem colProjection_bdd {n : ℕ} (x : Gas n) :
    BddAbove (Set.range (colProjection x)) := by
  refine ⟨energy x / Count n, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact colProjection_le x e

private theorem colProjection_continuous (n : ℕ)
    (e : {v : V // ‖v‖ = 1}) :
    Continuous (fun x : Gas n => colProjection x e) := by
  unfold colProjection
  fun_prop

private theorem colProjection_sup_lowerSemicontinuous (n : ℕ) :
    LowerSemicontinuous (fun x : Gas n => ⨆ e, colProjection x e) := by
  letI : Nonempty {v : V // ‖v‖ = 1} := ⟨colUnit⟩
  intro x a ha
  change a < ⨆ e, colProjection x e at ha
  have hex : ∃ e, a < colProjection x e := by
    by_contra! h
    exact (not_le_of_gt ha) (ciSup_le h)
  obtain ⟨e, he⟩ := hex
  have hev : ∀ᶠ y in 𝓝 x, a < colProjection y e :=
    ((colProjection_continuous n e).tendsto x).eventually (eventually_gt_nhds he)
  filter_upwards [hev] with y hy
  exact lt_of_lt_of_le hy (le_ciSup (colProjection_bdd y) e)

theorem measurable_collinearity (n : ℕ) :
    Measurable (collinearity (n := n)) := by
  have hm : Measurable (fun x : Gas n => ⨆ e, colProjection x e) :=
    (colProjection_sup_lowerSemicontinuous n).measurable
  change Measurable (fun x : Gas n => 1 - (⨆ e, colProjection x e) / 3)
  exact measurable_const.sub (hm.div_const 3)

theorem collinear_bounds {n : ℕ} {x : Gas n} (hx : x ∈ shell n) :
    0 ≤ collinearity x ∧ collinearity x ≤ 1 := by
  letI : Nonempty {v : V // ‖v‖ = 1} := ⟨colUnit⟩
  have hn : 0 < Count n := by
    unfold Count
    positivity
  have hupper : (⨆ e, colProjection x e) ≤ 3 := by
    refine ciSup_le fun e => ?_
    calc
      colProjection x e ≤ energy x / Count n := colProjection_le x e
      _ = 3 := (div_eq_iff hn.ne').2 hx.1
  have hnonneg : 0 ≤ colProjection x colUnit := by
    unfold colProjection
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hn.le
  have hlower : 0 ≤ (⨆ e, colProjection x e) :=
    hnonneg.trans (le_ciSup (colProjection_bdd x) colUnit)
  change 0 ≤ 1 - (⨆ e, colProjection x e) / 3 ∧
    1 - (⨆ e, colProjection x e) / 3 ≤ 1
  constructor <;> linarith

end Landau
