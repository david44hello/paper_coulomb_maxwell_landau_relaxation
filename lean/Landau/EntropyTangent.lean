-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma entropy_tangent_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * log b ≤ a * log a + b - a := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using hb.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb h)
    rw [Real.log_div hb.ne' h.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlog h.le
    rw [sub_mul (b / a) 1 a, div_mul_cancel₀ _ h.ne', one_mul] at hmul
    linarith only [hmul]

theorem entropy_tangent {n : ℕ} {f g : Field n}
    (hf : Density (πN n) f) (hg : Density (πN n) g)
    (hi : FiniteH (πN n) f) (hj : FiniteH (πN n) g)
    (hm : MemLp f 2 (πN n)) (hl : MemLp (fun x => log (g x)) 2 (πN n)) (ha : awayZero g) :
    (∫ x, f x * log (g x) ∂πN n) - (∫ x, g x * log (g x) ∂πN n) ≤ H (πN n) f - H (πN n) g := by
  obtain ⟨a, ha0, hag⟩ := ha
  have hfi : Integrable f (πN n) := density_integrable hf
  have hgi : Integrable g (πN n) := density_integrable hg
  have hff : Integrable (fun x => f x * log (f x)) (πN n) := hi
  have hfg : Integrable (fun x => f x * log (g x)) (πN n) :=
    hm.integrable_mul hl
  have hadd : Integrable (fun x => f x * log (f x) + g x) (πN n) :=
    hff.add hgi
  have hbound : (∫ x, f x * log (g x) ∂πN n) ≤ H (πN n) f := by
    calc
      (∫ x, f x * log (g x) ∂πN n)
          ≤ ∫ x, f x * log (f x) + g x - f x ∂πN n := by
            refine integral_mono_ae hfg (hadd.sub hfi) ?_
            filter_upwards [hf.nonneg, hag] with x hx hy
            exact entropy_tangent_pointwise hx (lt_of_lt_of_le ha0 hy)
      _ = H (πN n) f := by
            rw [integral_sub hadd hfi, integral_add hff hgi, hg.mass, hf.mass]
            simp [H]
  exact sub_le_sub hbound le_rfl

end Landau
