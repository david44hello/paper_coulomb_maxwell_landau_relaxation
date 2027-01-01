-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketVoucher
public import Landau.TicketNumerical
public import Landau.TicketProject
public import Landau.TicketOuter
public import Landau.TicketAvg
public import Landau.TicketSubset
public import Landau.TicketIntegrate
public import Landau.PeelSeven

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


theorem bill_conditional (hproj : ProjectionLaw) (h7 : Seven 39 1860)
    (hγ : -4 ≤ γ) (hg : γ ≤ 0) (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (hu : ContDiff ℝ ∞ u) (hn : ∀ x, 0 < u x) (hp : ∀ J, Factor J (p J))
    (r : Frame A 5) (i : Idx n) (hi : i ∈ Aᶜ) (a : Data A) :
    avg r (bill L ψ p u Aᶜ i) a ≤ blockConstant projectionBound *
      (avg r (hotCharge γ u Aᶜ) a + avg r (fun x => hotTail L Aᶜ x * u x ^ 2) a) := by
  have hd : 0 ≤ avg r (hotCharge γ u Aᶜ) a :=
    integral_nonneg fun _ => charge_nonneg _ _ _ _
  have ht : 0 ≤ avg r (fun x => hotTail L Aᶜ x * u x ^ 2) a :=
    integral_nonneg fun _ => mul_nonneg (hot_tail_nonneg _ _ _) (sq_nonneg _)
  have hB := projection_positive
  by_cases h : 6 ≤ 21 * variance 5 a ∧ L < 3 * Count n - observed a
  · have hv := voucher_dual hc hp hB.le (seven_projection hproj) r a h.1 hu hn (r.back i)
    rw [r.right _ (Finset.mem_compl.mp hi)] at hv
    have hw := raw_seven h7 h.1 hγ hg (hu.comp (r.fill_smooth a)) (fun y => (hn _).le)
    exact hot_number hB.le h.1 (integral_nonneg (fun _ => sq_nonneg _)) hd ht hv hw
      (charge_average r a h.1 hg hγ hu) (ticket_extent r a hu.continuous h.1 h.2)
  rw [cold_zero r a hl i hi h]
  exact mul_nonneg (by unfold blockConstant; positivity) (add_nonneg hd ht)

theorem bill_block (hproj : ProjectionLaw) (h7 : Seven 39 1860)
    (hγ : -4 ≤ γ) (hg : γ ≤ 0) (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (hu : ContDiff ℝ ∞ u) (hn : ∀ x, 0 < u x) (hp : ∀ J, Factor J (p J))
    (S : Finset (Idx n)) (hS : S ∈ sevens n) (i : Idx n) (hi : i ∈ S) :
    (∫ x, bill L ψ p u S i x ∂πN n) ≤ blockConstant projectionBound *
      ((∫ x, hotCharge γ u S x ∂πN n) + ∫ x, hotTail L S x * u x ^ 2 ∂πN n) := by
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hcount := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hcount
  obtain ⟨r⟩ := make_frame (k := 5) (A := Sᶜ) (by omega)
  obtain ⟨ν,hν⟩ := hproj (by norm_num) r
  have hi' : i ∈ (Sᶜ)ᶜ := by simpa using hi
  have w := bill_integrate hν hu i (bill_integrable hc hp hu.continuous _ _)
    (bill_conditional hproj h7 hγ hg hc hl hu hn hp r i hi')
  simpa only [compl_compl] using w

end Peel

end Landau
