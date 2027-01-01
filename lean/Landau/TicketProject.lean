-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketOne
public import Landau.TicketAffine
public import Landau.TicketSpecial

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

open scoped ContDiff
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ} {p : Family n}

theorem projection_positive : 0 < projectionBound := by unfold projectionBound; positivity

theorem seven_projection (hp : ProjectionLaw) : SevenProjection projectionBound := by
  intro v T hT i g hm hn hi
  obtain ⟨hint,hscale⟩ := projected_affine v T hT g hm hn hi
  have h := projected_one hp i (fun x => g (v + √T • x))
    (hm.comp (by fun_prop)) (fun x => hn _) hint
  refine h.trans ((mul_le_mul_of_nonneg_left hscale (exp_pos _).le).trans ?_)
  rw [← mul_assoc]
  exact le_rfl

theorem charge_nonneg (γ : ℝ) (u : Field n) (S : Finset (Idx n)) (x : Gas n) :
    0 ≤ hotCharge γ u S x := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  unfold pairCharge
  positivity

theorem hot_tail_nonneg (L : ℝ) (S : Finset (Idx n)) (x : Gas n) :
    0 ≤ hotTail L S x :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem cold_zero (r : Frame A 5) (a : Data A) (hl : 48 ≤ L) (i : Idx n) (hi : i ∈ Aᶜ)
    (h : ¬ (6 ≤ 21 * variance 5 a ∧ L < 3 * Count n - observed a)) :
    avg r (bill L ψ p u Aᶜ i) a = 0 := by
  unfold avg
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero ..)
  filter_upwards [gas_shell 5] with y hy
  have hz : fill r a y ∉ special L Aᶜ i := fun hx => h (hot_special r a hy hl hi hx)
  simp only [bill,reward,Set.indicator_of_notMem hz,mul_zero]

end Peel

end Landau
