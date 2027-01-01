-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TicketExp
public import Landau.TicketFixed
public import Landau.TicketBox
public import Landau.TicketRequest
public import Landau.PeelDual
public import Landau.PeelDerivative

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

private lemma voucher_mul_integrable (hu : Continuous u)
    {s : Field n} {M : ℝ} (hs : Boxed s M) :
    Integrable (fun y => u y ^ 2 * s y) (πN n) := by
  have hint : Integrable (fun y => u y ^ 2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hu.pow 2) 1)
  refine (hint.mul_const M).mono' ((hu.pow 2).measurable.mul hs.meas).aestronglyMeasurable ?_
  filter_upwards with y
  change ‖u y ^ 2 * s y‖ ≤ u y ^ 2 * M
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hs.bound y).1)]
  exact mul_le_mul_of_nonneg_left (hs.bound y).2 (sq_nonneg _)

private lemma voucher_sum_le {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (w : ι → ℝ) (g : ι → Ω → ℝ) {C : ℝ}
    (hw : (∑ j, w j) = 1)
    (hg : ∀ j, Integrable (g j) μ)
    (hle : ∀ j, w j * (∫ y, g j y ∂μ) ≤ w j * C) :
    Integrable (fun y => ∑ j, w j * g j y) μ ∧
      (∫ y, ∑ j, w j * g j y ∂μ) ≤ C := by
  classical
  have aux (s : Finset ι) :
      Integrable (fun y => ∑ j ∈ s, w j * g j y) μ ∧
        (∫ y, ∑ j ∈ s, w j * g j y ∂μ) ≤ (∑ j ∈ s, w j) * C := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have hjint : Integrable (fun y => w j * g j y) μ :=
        (hg j).const_mul (w j)
      refine ⟨hjint.add ih.1, ?_⟩
      rw [integral_add hjint ih.1, integral_const_mul, add_mul]
      exact add_le_add (hle j) ih.2
  obtain ⟨hint, hbound⟩ := aux Finset.univ
  rw [hw, one_mul] at hbound
  exact ⟨hint, hbound⟩

theorem voucher_dual (hc : MarkCut L ψ) {p : Family n} (hp : ∀ J, Factor J (p J))
    (hB : 0 ≤ B) (hs : SevenProjection B) (r : Frame A 5) (a : Data A)
    (he : 6 ≤ 21 * variance 5 a) (hu : ContDiff ℝ ∞ u) (hn : ∀ x, 0 < u x)
    (i : Idx 5) :
    avg r (bill L ψ p u Aᶜ (r.inc i)) a ≤ rawH (squareData (u ∘ fill r a)) +
      (1+B) * (∫ y, u (fill r a y) ^ 2 ∂πN 5) := by
  let U : Field 5 := u ∘ fill r a
  let w : Finset (Idx n) → ℝ := ticket ψ Aᶜ (r.inc i) (fill r a 0)
  let s : Finset (Idx n) → Field 5 :=
    fun J y => score (p J) (r.inc i) (fill r a y)
  let g : Finset (Idx n) → Field 5 := fun J y => U y ^ 2 * s J y
  let C : ℝ := rawH (squareData U) + (1+B) * (∫ y, U y ^ 2 ∂πN 5)
  have hU : ContDiff ℝ ∞ U := hu.comp (r.fill_smooth a)
  have hU0 : ∀ y, 0 ≤ U y := fun y => (hn (fill r a y)).le
  have hw : (∑ J, w J) = 1 ∧ ∀ J, w J ∈ Icc (0 : ℝ) 1 :=
    ticket_sum hc Aᶜ (r.inc i) (fill r a 0)
  have hbox (J : Finset (Idx n)) : ∃ M, Boxed (s J) M := by
    obtain ⟨M, hM⟩ := (hp J).score_box
    exact ⟨M, (hM (r.inc i)).precomp (r.fill_meas a)⟩
  have hg (J : Finset (Idx n)) : Integrable (g J) (πN 5) := by
    obtain ⟨M, hM⟩ := hbox J
    exact voucher_mul_integrable hU.continuous hM
  have hle (J : Finset (Idx n)) :
      w J * (∫ y, g J y ∂πN 5) ≤ w J * C := by
    by_cases hj : w J = 0
    · simp [hj]
    change ticket ψ Aᶜ (r.inc i) (fill r a 0) J ≠ 0 at hj
    obtain ⟨hi, hJ⟩ := ticket_live hj
    obtain ⟨M, hM⟩ := hbox J
    have hexp : (∫ y, exp (s J y) ∂πN 5) ≤ 1+B :=
      projected_exp hB hs r a he i (hp J) hi hJ
    have hdual : (∫ y, g J y ∂πN 5) ≤ C :=
      raw_dual hU hU0 hM (add_nonneg zero_le_one hB) hexp
    exact mul_le_mul_of_nonneg_left hdual (hw.2 J).1
  obtain ⟨hint, hbound⟩ := voucher_sum_le w g hw.1 hg hle
  obtain ⟨M, hR⟩ := reward_box hc hp Aᶜ (r.inc i)
  have hbill : Integrable
      (fun y => bill L ψ p u Aᶜ (r.inc i) (fill r a y)) (πN 5) :=
    voucher_mul_integrable hU.continuous (hR.precomp (r.fill_meas a))
  refine le_trans (integral_mono hbill hint ?_) hbound
  intro y
  change U y ^ 2 * reward L ψ p Aᶜ (r.inc i) (fill r a y) ≤
    ∑ J, w J * g J y
  calc
    _ ≤ U y ^ 2 * voucher ψ p Aᶜ (r.inc i) (fill r a y) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold reward
      by_cases hy : fill r a y ∈ special L Aᶜ (r.inc i)
      · simp [hy]
      · simpa [hy] using
          (voucher_nonneg (p := p) hc Aᶜ (r.inc i) (fill r a y))
    _ = ∑ J, w J * g J y := by
      unfold voucher
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro J _
      rw [ticket_frozen r a (r.inc i) ψ J y]
      exact mul_left_comm (U y ^ 2) (w J) (s J y)

end Peel

end Landau
