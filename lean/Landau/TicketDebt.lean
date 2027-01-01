-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketMeasCharge
public import Landau.TicketMeasTail
public import Landau.TicketSumOne
public import Landau.TicketSumTwo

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

private lemma debt_integral_bound {ι : Type} (s : Finset ι)
    (g : ι → Field n) (G : Field n) (c : ℝ)
    (hg : ∀ i, Integrable (g i) (πN n))
    (hG : Integrable G (πN n))
    (h : ∀ x, (∑ i ∈ s, g i x) ≤ c * G x) :
    (∑ i ∈ s, ∫ x, g i x ∂πN n) ≤ c * ∫ x, G x ∂πN n := by
  classical
  have hs (t : Finset ι) :
      Integrable (fun x => ∑ i ∈ t, g i x) (πN n) ∧
      (∫ x, ∑ i ∈ t, g i x ∂πN n) = ∑ i ∈ t, ∫ x, g i x ∂πN n := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      constructor
      · exact (hg i).add ih.1
      · rw [integral_add (hg i) ih.1, ih.2]
  rw [← (hs s).2, ← integral_const_mul]
  exact integral_mono (hs s).1 (hG.const_mul c) h

private lemma debt_charge_count (γ : ℝ) (u : Field n) (x : Gas n) :
    (∑ S ∈ sevens n, hotCharge γ u S x) ≤
      Count n ^ 5 * fullCharge γ (rotation u) x := by
  refine count_pair (pairCharge γ (rotation u) x) ?_ ?_
  · intro i j
    unfold pairCharge
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  · intro i
    have hr : rotation u i i x = 0 := by
      simp [rotation, cross]
    simp [pairCharge, hr]

private lemma debt_tail_count (L : ℝ) (u : Field n) (x : Gas n) :
    (∑ S ∈ sevens n, hotTail L S x * u x ^ 2) ≤
      Count n ^ 6 * (markTail (L/7) x * squareData u x) := by
  unfold squareData
  rw [← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine count_single (n := n)
    (fun i => if L/7 < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) ?_
  intro i
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma debt_mark_integrable (L : ℝ) (hu : Continuous u) :
    Integrable (fun x => markTail (L/7) x * squareData u x) (πN n) := by
  exact (block_integrable L hu Finset.univ).2

theorem sum_hot_debt (γ L : ℝ) (hu : ContDiff ℝ ∞ u) :
    (∑ S ∈ sevens n, ((∫ x, hotCharge γ u S x ∂πN n) +
      (∫ x, hotTail L S x * u x ^ 2 ∂πN n))) ≤
    Count n ^ 6 * (markD γ (rotation u) + markT (L/7) (squareData u)) := by
  have hN : Count n ≠ 0 := by
    unfold Count
    positivity
  have hscale (a : ℝ) :
      Count n ^ 5 * a = Count n ^ 6 * (a / Count n) := by
    rw [show Count n ^ 6 = Count n ^ 5 * Count n by ring,
      mul_assoc, mul_comm (Count n) (a / Count n), div_mul_cancel₀ _ hN]
  rw [Finset.sum_add_distrib, mul_add]
  apply add_le_add
  · unfold markD
    rw [← hscale]
    exact debt_integral_bound (sevens n) (hotCharge γ u)
      (fullCharge γ (rotation u)) (Count n ^ 5)
      (fun S => (charge_integrable γ hu S).1.2)
      (charge_integrable γ hu Finset.univ).2
      (debt_charge_count γ u)
  · unfold markT
    exact debt_integral_bound (sevens n)
      (fun S x => hotTail L S x * u x ^ 2)
      (fun x => markTail (L/7) x * squareData u x) (Count n ^ 6)
      (fun S => (block_integrable L hu.continuous S).2)
      (debt_mark_integrable L hu.continuous)
      (debt_tail_count L u)

end Peel

end Landau
