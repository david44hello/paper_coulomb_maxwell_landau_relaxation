-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelProjection
public import Landau.PeelJacobian
public import Landau.PeelVariance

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

theorem avg_empty (hp : Polar r ν) (hcψ : MarkCut L ψ) (hu : Continuous u) (hd : Density (πN n) (squareData u))
    (hA : A = ∅) (a : Data A) : avg r (bulk u ψ A) a ≤ 1 := by
  let _ := hp.probability
  let _ := gas_probability n
  obtain ⟨hm,hi,hb⟩ := bulk_data hcψ hu A
  have hh := (hp.formula _ hm hi).2
  have he : (∫ b, avg r (bulk u ψ A) b ∂ν) = avg r (bulk u ψ A) a := by
    have hc (b : Data A) : b = a := by
      funext i
      exact False.elim ((Finset.ne_empty_iff_nonempty.mpr ⟨i.val,i.property⟩) hA)
    have hconst : avg r (bulk u ψ A) = fun _ => avg r (bulk u ψ A) a :=
      funext fun b => congrArg _ (hc b)
    conv_lhs => rw [hconst]
    simp
  rw [← he, ← hh, ← hd.mass]
  exact integral_mono hi (density_integrable hd) (fun x => (hb x).2)

theorem projected_score (hc : ChainRule) (hp : Polar r ν)
    (hcψ : MarkCut L ψ) (hu : Continuous u) (hd : Density (πN n) (squareData u)) (hA : 16 * A.card ≤ n+2) (hL : 48 ≤ L) :
    ∃ p, Factor A p ∧ ∀ᵐ a ∂ν, ∀ v : Gas n, readout A v = a →
      0 < avg r (bulk u ψ A) a →
        log (avg r (bulk u ψ A) a) ≤ 5 * observed a + total A p v := by
  obtain ⟨⟨C,hb⟩,hi,hm,hs⟩ := project hp hcψ hu hd
  obtain ⟨p,hp',hchain⟩ := chain_upper hc hb hi hm hs
  refine ⟨p,hp',?_⟩
  filter_upwards [hchain.filter_mono hp.absolute.ae_le] with a ha
  intro v hv hpos
  by_cases hz : A = ∅
  · obtain ⟨_, ht⟩ := hp'.total_box
    exact (Real.log_nonpos hpos.le (avg_empty hp hcψ hu hd hz a)).trans
      (add_nonneg (mul_nonneg (by norm_num) (observed_nonneg a)) (ht.bound v).1)
  have hc' : (1:ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hz)
  obtain ⟨he,he'⟩ := avg_support hcψ hL a hpos
  have hr := reference_bound r hA hc' a he he'
  have hlt : used k a < 3 * Count n := by linarith [used_upper r hA a]
  have hrf : 0 < reference k a := by rw [reference,ite_eq_left hlt]; positivity
  have hs' := ha v hv (mul_pos hrf hpos)
  change log (reference k a * avg r (bulk u ψ A) a) ≤ 1 + total A p v at hs'
  rw [Real.log_mul hrf.ne' hpos.ne', reference, ite_eq_left hlt, Real.log_exp] at hs'
  linarith

end Peel

end Landau
