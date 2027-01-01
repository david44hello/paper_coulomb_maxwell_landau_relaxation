-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelCoeff
public import Landau.PeelOrbit
public import Landau.PeelLocal
public import Landau.PeelScore
public import Landau.PeelRawBridge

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


theorem local_entropy (hproj : ProjectionLaw) (hchain : ChainRule)
    {C : ℝ} (hC : 0 < C) (hm : MaxwellLSI C) (hc : MarkCut L ψ)
    (hl : 48 ≤ L) (hn : 10 ≤ n) (hu : ContDiff ℝ ∞ u) (hf : ∀ x, 0 < u x)
    (hd : Density (πN n) (squareData u)) (A : Finset (Idx n)) :
    ∃ q : Idx n → Field n, Factor A q ∧
      H (πN n) (bulk u ψ A) ≤ 4*C/Count n * slowD u ψ A +
        5 * obsCost u ψ A + scoreCost u ψ A q := by
  by_cases hA : 32 * A.card ≤ n+2
  · obtain ⟨r⟩ := make_frame (A := A) (k := n - A.card) (by omega)
    obtain ⟨hk,hc'⟩ := coeff_block r hn hA hC
    obtain ⟨ν,hpol⟩ := hproj (by omega) r
    obtain ⟨q,hq,hlog⟩ := projected_score hchain hpol hc hu.continuous hd (by omega) hl
    refine ⟨q,hq,local_integrate hpol hc hu hd hq ?_⟩
    filter_upwards [hlog] with a ha
    apply raw_bridge hc hu.continuous r a hq (ha _ (r.read_fill a 0))
    exact (orbit_raw hC hm hk hc r a hu hf).trans
      (mul_le_mul_of_nonneg_right hc' (integral_nonneg fun y => slow_nonnegative hc u A _))
  have he : Count n / 32 < A.card := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
    unfold Count
    exact_mod_cast (not_le.mp hA)
  exact ⟨_,zero_factor A,inactive_estimate hc hl he hu.continuous
    (by unfold Count; positivity) (zero_factor A)⟩

theorem split_entropy (hproj : ProjectionLaw) (hchain : ChainRule)
    {C : ℝ} (hC : 0 < C) (hm : MaxwellLSI C) (hc : MarkCut L ψ)
    (hl : 48 ≤ L) (hn : 10 ≤ n) (hu : ContDiff ℝ ∞ u) (hf : ∀ x, 0 < u x)
    (hd : Density (πN n) (squareData u)) :
    ∃ p : Family n, (∀ A, Factor A (p A)) ∧
      markH ψ (squareData u) ≤ 4*C/Count n * (∑ A, slowD u ψ A) +
        5 * (∑ A, obsCost u ψ A) + ∑ A, scoreCost u ψ A (p A) := by
  choose q hq h using local_entropy hproj hchain hC hm hc hl hn hu hf hd
  refine ⟨q,hq,?_⟩
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun A _ => h A

end Peel

end Landau
