-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EnergyLsc
public import Landau.EntropyLower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Time measurability on [0,∞), written using the constant continuation to
negative times to avoid conditions on the chosen representatives there. -/
def rateMeasurable (n : ℕ) : Prop :=
  ∀ {Q : Field n → ℝ≥0∞} {S : Flow n}, Generated Q S →
    ∀ {F : Field n}, Density (πN n) F → MemLp F 2 (πN n) →
    Measurable (fun t : ℝ => rate Q (S (max t 0) F))

theorem entropy_transfer (hmeas : rateMeasurable n)
    {A : ℕ → Field n → ℝ≥0∞} {Q : Field n → ℝ≥0∞}
    {U : ℕ → Flow n} {S : Flow n}
    (hu : ∀ k, Generated (A k) (U k)) (hs : Generated Q S) (hl : lowerRate A Q)
    {F : ℕ → Field n} {G : Field n}
    (hf : ∀ k, Density (πN n) (F k) ∧ FiniteH (πN n) (F k) ∧ MemLp (F k) 2 (πN n))
    (hg : Density (πN n) G)
    (hstart : Tendsto (fun k => entropy (F k)) atTop (𝓝 (entropy G)))
    (hconv : ∀ t, 0 ≤ t →
      Tendsto (fun k => eLpNorm (U k t (F k) - S t G) 1 (πN n)) atTop (𝓝 0))
    (hstep : ∀ k, entropyLawAt (A k) (U k) (F k)) :
    entropyLawAt Q S G := by
  intro t ht
  let H := fun k r => entropy (U k r (F k))
  let D := fun k (r : ℝ) => rate (A k) (U k (max r 0) (F k))
  let H' := fun r => entropy (S r G)
  let D' := fun r => rate Q (S r G)
  have h0 : H' 0 = entropy G := by unfold H'; rw [hs.start]
  have h0k (k) : H k 0 = entropy (F k) := by unfold H; rw [(hu k).start]
  have he (k) : H k t + (∫⁻ r in Ioc 0 t, D k r) ≤ H k 0 := by
    have eq : (∫⁻ r in Ioc 0 t, D k r) =
        ∫⁻ r in Ioc 0 t, rate (A k) (U k r (F k)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t))]
        with r hr
      unfold D
      rw [max_eq_left hr.1.le]
    rw [eq,h0k]
    exact hstep k t ht
  have hfi (k) (r : ℝ) (hr : 0 ≤ r) :=
    propagated_density (hu k) (hf k).1 hr
  rw [← h0]
  refine pass_entropy (G := H') (E := D') he
    (fun k => hmeas (hu k) (hf k).1 (hf k).2.2) ?_ ?_ ?_
  · simp_rw [h0,h0k]
    exact hstart
  · exact entropy_L1_lsc _ _ (fun k => ⟨hfi k t ht.le,
      (propagated_finite (hu k) (hf k).1 (hf k).2.1 ht.le).1⟩)
      (propagated_density hs hg ht.le) (hconv t ht.le)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t))]
      with r hr
    unfold D
    rw [max_eq_left hr.1.le]
    exact hl _ _ (fun k => hfi k r hr.1.le) (propagated_density hs hg hr.1.le)
      (hconv r hr.1.le)

end Landau
