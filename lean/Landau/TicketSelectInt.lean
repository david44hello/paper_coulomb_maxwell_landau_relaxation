-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketDominate
public import Landau.PeelBulkMeasure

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

private lemma request_sum_integrals {ι : Type} (s : Finset ι) (g : ι → Gas n → ℝ)
    (hg : ∀ i, Integrable (g i) (πN n)) :
    Integrable (fun x => ∑ i ∈ s, g i x) (πN n) ∧
      (∫ x, ∑ i ∈ s, g i x ∂πN n) = ∑ i ∈ s, ∫ x, g i x ∂πN n := by
  constructor
  · apply integrable_finsetSum
    intro i _
    exact hg i
  · apply integral_finsetSum
    intro i _
    exact hg i

theorem integrate_requests (hc : MarkCut L ψ) (hl : 48 ≤ L) (hn : 10 ≤ n)
    (hu : ContDiff ℝ ∞ u) {p : Family n} (hp : ∀ J, Factor J (p J))
    (hb : ∀ S i, Integrable (bill L ψ p u S i) (πN n)) :
    Count n ^ 6 * (∑ J, scoreCost u ψ J (p J)) ≤
      3000000 * ∑ S ∈ sevens n, ∑ i ∈ S, ∫ x, bill L ψ p u S i x ∂πN n := by
  have hleft := request_sum_integrals (n := n)
    (Finset.univ : Finset (Finset (Idx n)))
    (fun J x => bulk u ψ J x * total J (p J) x)
    (fun J => (bulk_integrals hc hu (hp J)).2.2.2)
  have hinner (S : Finset (Idx n)) :=
    request_sum_integrals (n := n) S (bill L ψ p u S) (hb S)
  have hright := request_sum_integrals (n := n) (sevens n)
    (fun S x => ∑ i ∈ S, bill L ψ p u S i x)
    (fun S => (hinner S).1)
  have hright_eq :
      (∫ x, ∑ S ∈ sevens n, ∑ i ∈ S, bill L ψ p u S i x ∂πN n) =
        ∑ S ∈ sevens n, ∑ i ∈ S, ∫ x, bill L ψ p u S i x ∂πN n := by
    rw [hright.2]
    exact Finset.sum_congr rfl (fun S _ => (hinner S).2)
  have h := integral_mono_ae (hleft.1.const_mul (Count n ^ 6))
    (hright.1.const_mul (3000000 : ℝ)) (by
      filter_upwards [gas_shell n] with x hx
      exact all_requests (p := p) hc hl hn hu.continuous x hx)
  rw [integral_const_mul, integral_const_mul, hleft.2, hright_eq] at h
  exact h

end Peel

end Landau
