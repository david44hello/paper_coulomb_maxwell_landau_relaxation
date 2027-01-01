-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketTransfer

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

theorem projected_exp (hB : 0 ≤ B) (hs : SevenProjection B)
    (r : Frame A 5) (a : Data A) (he : 6 ≤ 21 * variance 5 a)
    (i : Idx 5) {J : Finset (Idx n)} {q : Idx n → Field n} (hp : Factor J q)
    (hi : r.inc i ∈ J) (hJ : ∀ j ∈ J, j ≠ r.inc i → j ∉ Aᶜ) :
    (∫ y, exp (score q (r.inc i) (fill r a y)) ∂πN 5) ≤ 1+B := by
  letI : IsProbabilityMeasure (πN 5) := gas_probability 5
  let g : V → ℝ := fun t =>
    q (r.inc i) (Function.update (fill r a 0) (r.inc i) t)
  have hu : Measurable (fun t : V =>
      Function.update (fill r a 0) (r.inc i) t) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = r.inc i
    · subst j
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne hj]
      exact measurable_const
  have hgm : Measurable g := (hp.meas (r.inc i)).comp hu
  have hgn : ∀ t, 0 ≤ g t := fun t => hp.nonneg (r.inc i) _
  have hgu : Integrable g volume ∧ (∫ t : V, g t) ≤ 1 :=
    hp.unit (r.inc i) hi (fill r a 0)
  have hq : (∫ y, q (r.inc i) (fill r a y) ∂πN 5) ≤ B := by
    calc
      _ = ∫ y : Gas 5, g (offset 5 a + √(variance 5 a) • y i) ∂πN 5 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => ticket_transfer hp r a i hJ y
      _ ≤ B * (∫ t : V, g t) :=
        hs (offset 5 a) (variance 5 a) he i g hgm hgn hgu.1
      _ ≤ B := mul_le_of_le_one_right hB hgu.2
  obtain ⟨M, hM⟩ := hp.bounded
  have hbox : Boxed (fun y => q (r.inc i) (fill r a y)) M := by
    refine ⟨(hp.meas (r.inc i)).comp (r.fill_meas a), ?_⟩
    intro y
    exact ⟨hp.nonneg _ _, hM _ _⟩
  have hqi : Integrable (fun y => q (r.inc i) (fill r a y)) (πN 5) :=
    hbox.integrable
  have hone : Integrable (fun _ : Gas 5 => (1 : ℝ)) (πN 5) :=
    integrable_const _
  calc
    _ ≤ (∫ y, 1 + q (r.inc i) (fill r a y) ∂πN 5) := by
      refine integral_mono_of_nonneg ?_ (hone.add hqi) ?_
      · exact Filter.Eventually.of_forall fun y => (Real.exp_pos _).le
      · refine Filter.Eventually.of_forall fun y => ?_
        change exp (log (max 1 (q (r.inc i) (fill r a y)))) ≤
          1 + q (r.inc i) (fill r a y)
        have hpos : 0 < max 1 (q (r.inc i) (fill r a y)) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        rw [Real.exp_log hpos]
        exact max_le (le_add_of_nonneg_right (hp.nonneg _ _))
          (le_add_of_nonneg_left zero_le_one)
    _ = 1 + (∫ y, q (r.inc i) (fill r a y) ∂πN 5) := by
      rw [integral_add hone hqi]
      simp
    _ ≤ 1+B := add_le_add le_rfl hq

end Peel

end Landau
