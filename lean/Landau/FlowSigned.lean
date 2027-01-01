-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Conservation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma signed_part_integrable {n : ℕ} {f : Field n}
    (hf : Integrable f (πN n)) :
    Integrable (fun x => max (f x) 0) (πN n) := by
  have he : (fun x => max (f x) 0) =
      (fun x => (1 / 2 : ℝ) * (f x + ‖f x‖)) := by
    funext x
    rw [Real.norm_eq_abs]
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
  rw [he]
  exact (hf.add hf.norm).const_mul (1 / 2 : ℝ)

private lemma signed_map_integrable {n : ℕ} {Q : Field n → ℝ≥0∞}
    {S : Flow n} (hs : Generated Q S) {f : Field n}
    (hf : Integrable f (πN n)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (S t f) (πN n) := by
  exact memLp_one_iff_integrable.mp
    (hs.contraction 1 le_rfl t ht f (memLp_one_iff_integrable.mpr hf)).1

theorem conserved_signed {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} (hs : Generated Q S)
    {u : Field n} (hu : Integrable u (πN n))
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, S t u x ∂πN n) = ∫ x, u x ∂πN n := by
  let p : Field n := fun x => max (u x) 0
  let m : Field n := fun x => max (-u x) 0
  have hp : Integrable p (πN n) := signed_part_integrable hu
  have hm : Integrable m (πN n) := signed_part_integrable hu.neg
  have hp₀ : (0 : Field n) ≤ᵐ[πN n] p := by
    exact Eventually.of_forall fun x => le_max_right (u x) 0
  have hm₀ : (0 : Field n) ≤ᵐ[πN n] m := by
    exact Eventually.of_forall fun x => le_max_right (-u x) 0
  have hsplit : u =ᵐ[πN n] p - m := by
    apply Eventually.of_forall
    intro x
    change u x = max (u x) 0 - max (-u x) 0
    rcases le_total 0 (u x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hneg : S t (-m) =ᵐ[πN n] -(S t m) := by
    simpa only [neg_one_smul] using hs.scale t ht (-1 : ℝ) m hm
  have hmap : S t u =ᵐ[πN n] (fun x => S t p x - S t m x) := by
    refine (hs.respects t ht u (p - m) hsplit).trans ?_
    rw [sub_eq_add_neg p m]
    refine (hs.add t ht p (-m) hp hm.neg).trans ?_
    filter_upwards [hneg] with x hx
    change S t (-m) x = -(S t m x) at hx
    change S t p x + S t (-m) x = S t p x - S t m x
    rw [hx, sub_eq_add_neg]
  have hSp : Integrable (S t p) (πN n) := signed_map_integrable hs hp ht
  have hSm : Integrable (S t m) (πN n) := signed_map_integrable hs hm ht
  calc
    (∫ x, S t u x ∂πN n) =
        ∫ x, S t p x - S t m x ∂πN n := integral_congr_ae hmap
    _ = (∫ x, S t p x ∂πN n) - (∫ x, S t m x ∂πN n) :=
      integral_sub hSp hSm
    _ = (∫ x, p x ∂πN n) - (∫ x, m x ∂πN n) := by
      rw [conserved_integral hs hp hp₀ ht, conserved_integral hs hm hm₀ ht]
    _ = ∫ x, p x - m x ∂πN n := (integral_sub hp hm).symm
    _ = ∫ x, u x ∂πN n := integral_congr_ae hsplit.symm

end Landau
