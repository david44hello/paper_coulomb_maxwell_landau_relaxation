-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkIntegrated
public import Landau.MarkLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {F : Field n} {L C : ℝ} {ψ : ℝ → ℝ}

theorem mark_fatou (hc : MarkCut L ψ) (hC : 0 ≤ C) (hf : Density (πN n) F)
    (hh : FiniteH (πN n) F) {q : ℕ → Field n}
    (hq : ∀ k, Density (πN n) (q k) ∧ FiniteH (πN n) (q k))
    (lim : ∀ᵐ x ∂πN n, Tendsto (fun k => q k x) atTop (𝓝 (F x)))
    {d : ℕ → ℝ} {D : ℝ} (hd : Tendsto d atTop (𝓝 D))
    (hb : ∀ k, markH ψ (q k) ≤ d k + C * markT (L/7) (q k)) :
    markH ψ F ≤ D + C * markT (L/7) F := by
  haveI := gas_probability n
  let p := fun (J : Finset (Idx n)) => (admissible J).indicator
    (maskWeight (fun s => ψ s ^ 2) J)
  let t := fun x : Gas n => C * markTail (L/7) x
  have he (a : Field n) (J) : (fun x => a x * p J x) = sector a (fun s => ψ s ^ 2) J := by
    funext x
    by_cases hx : x ∈ admissible J <;> simp [p,sector,hx]
  have hte (a : Field n) : (∫ x, t x * a x ∂πN n) = C * markT (L/7) a := by
    simp only [t,mul_assoc,integral_const_mul,markT]
  have ht : ∀ᵐ x ∂πN n, t x ≤ C * (3 * Count n) := by
    filter_upwards [gas_shell n] with x hx
    exact mul_le_mul_of_nonneg_left (mark_tail_data _ x hx).2 hC
  have hp (J) : ∀ᵐ x ∂πN n, 0 ≤ p J x :=
    ae_of_all _ (Set.indicator_nonneg (fun x _ => (mark_prob hc x J).1))
  have h1 (a : Field n) (ha : a = F ∨ ∃ k, a = q k) :
      (∀ J, FiniteH (πN n) (fun x => a x * p J x)) ∧
        Integrable (fun x => t x * a x) (πN n) := by
    have hda : Density (πN n) a ∧ FiniteH (πN n) a := by
      rcases ha with rfl | ⟨k,rfl⟩
      · exact ⟨hf,hh⟩
      · exact hq k
    simp only [he,t,mul_assoc]
    exact ⟨mark_integrable hc hda.1 hda.2,(mark_tail_integrable _ hda.1).const_mul C⟩
  have h := finite_sum_fatou q F (fun k => (hq k).1) hf lim p t _ ht hp h1 d D hd
  simp only [he,hte] at h
  exact h hb

end Landau
