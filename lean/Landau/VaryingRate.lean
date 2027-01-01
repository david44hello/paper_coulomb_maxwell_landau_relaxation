-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StrongPass

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Lower semicontinuity through a sequence of forms and densities. -/
def lowerRate (A : ℕ → Field n → ℝ≥0∞) (Q : Field n → ℝ≥0∞) : Prop :=
  ∀ F : ℕ → Field n, ∀ G : Field n, (∀ i, Density (πN n) (F i)) →
    Density (πN n) G → Tendsto (fun i => eLpNorm (F i - G) 1 (πN n)) atTop (𝓝 0) →
    rate Q G ≤ liminf (fun i => rate (A i) (F i)) atTop

theorem lower_dominated {A : ℕ → Field n → ℝ≥0∞} {Q : Field n → ℝ≥0∞}
    (hl : lscForm Q)
    (h : ∀ᶠ i in atTop, ∀ f, MemLp f 2 (πN n) → Q f ≤ A i f) :
    lowerRate A Q := by
  intro F G hF hG ht
  refine (rate_lsc hl hF hG ht).trans (liminf_le_liminf ?_)
  filter_upwards [h] with i hi
  exact mul_le_mul_right (hi _ (square_root_mem (hF i))) _

theorem lower_regular {γ : ℝ} (hg : γ ≤ 0)
    (hl : ∀ k, lscForm (n := n) (regularForm γ (level k))) :
    lowerRate (fun k => regularForm γ (level k)) (form (n := n) γ) := by
  intro F G hF hG ht
  rw [rates_sup hg]
  refine iSup_le fun k => ?_
  have hdom : ∀ᶠ i in atTop, ∀ f : Field n, MemLp f 2 (πN n) →
      regularForm γ (level k) f ≤ regularForm γ (level i) f := by
    filter_upwards [eventually_ge_atTop k] with i hi
    intro f _
    exact (monotone_form hg f).1 (level_range i) (level_range k) (level_antitone hi)
  exact lower_dominated (hl k) hdom F G hF hG ht

theorem fixed_lower {Q : Field n → ℝ≥0∞} (hl : lscForm Q) :
    lowerRate (fun _ => Q) Q :=
  lower_dominated hl (Eventually.of_forall fun _ _ _ => le_rfl)

end Landau
