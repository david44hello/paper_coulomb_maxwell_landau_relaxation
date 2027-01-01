-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketMeasCharge
public import Landau.TicketMeasTail
public import Landau.PeelLaw
public import Landau.PeelConstants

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


theorem bill_integrate (h : Polar r ν) (hu : ContDiff ℝ ∞ u)
    (i : Idx n) (hb : Measurable (bill L ψ p u Aᶜ i) ∧ Integrable (bill L ψ p u Aᶜ i) (πN n))
    (hs : ∀ a, avg r (bill L ψ p u Aᶜ i) a ≤ K *
      (avg r (hotCharge γ u Aᶜ) a + avg r (fun x => hotTail L Aᶜ x * u x ^ 2) a)) :
    (∫ x, bill L ψ p u Aᶜ i x ∂πN n) ≤ K *
      ((∫ x, hotCharge γ u Aᶜ x ∂πN n) + ∫ x, hotTail L Aᶜ x * u x ^ 2 ∂πN n) := by
  obtain ⟨hm,hi⟩ := (charge_integrable γ hu Aᶜ).1
  obtain ⟨hm',hi'⟩ := block_integrable L hu.continuous Aᶜ
  obtain ⟨h1,e1⟩ := h.formula _ hb.1 hb.2
  obtain ⟨h2,e2⟩ := h.formula _ hm hi
  obtain ⟨h3,e3⟩ := h.formula _ hm' hi'
  have hw := integral_mono h1 ((h2.add h3).const_mul K) hs
  rw [integral_const_mul,integral_add' h2 h3] at hw
  rw [e1,e2,e3]
  exact hw

theorem bill_sum (hN : 10 ≤ n) {D T : ℝ} (hB : 0 ≤ B)
    (hdebt : (∑ S ∈ sevens n, ((∫ x, hotCharge γ u S x ∂πN n) +
      (∫ x, hotTail L S x * u x ^ 2 ∂πN n))) ≤ Count n ^ 6 * (D + T))
    (he : ∀ S ∈ sevens n, ∀ i ∈ S,
      (∫ x, bill L ψ p u S i x ∂πN n) ≤ blockConstant B *
      ((∫ x, hotCharge γ u S x ∂πN n) + ∫ x, hotTail L S x * u x ^ 2 ∂πN n))
    (hb : Count n ^ 6 * (∑ J, scoreCost u ψ J (p J)) ≤
      3000000 * ∑ S ∈ sevens n, ∑ i ∈ S, ∫ x, bill L ψ p u S i x ∂πN n) :
    (∑ J, scoreCost u ψ J (p J)) ≤ fastConstant B * (D + T) := by
  let t := fun S => (∫ x, hotCharge γ u S x ∂πN n) + ∫ x, hotTail L S x * u x ^ 2 ∂πN n
  have hpos : 0 ≤ 7 * blockConstant B := by unfold blockConstant; positivity
  have h1 : (∑ S ∈ sevens n, ∑ i ∈ S, ∫ x, bill L ψ p u S i x ∂πN n) ≤
      7 * blockConstant B * ∑ S ∈ sevens n, t S := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    refine (Finset.sum_le_sum (he S hS)).trans ?_
    have hcard := (Finset.mem_powersetCard.mp hS).2
    change (∑ _i ∈ S, blockConstant B * t S) ≤ _
    rw [Finset.sum_const,hcard,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hdebt hpos)
  apply le_of_mul_le_mul_left _ (show 0 < Count n ^ 6 by unfold Count; positivity)
  exact hb.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 3000000)).trans_eq
    (by unfold fastConstant; ring))

end Peel

end Landau
