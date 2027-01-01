-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Closed
public import Landau.CovarianceLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- Sharp Poincaré inequality on that round shell. -/
def RoundPoincare : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ f : Field n, ContDiff ℝ ∞ f →
    ENNReal.ofReal (variance (πN n) f) ≤ ENNReal.ofReal (3*Count n/(3*Count n-4)) * round f

/-- The two gradient estimates for projection onto covariance functions. -/
def CovarianceLaw.transfer {n : ℕ} (P : CovarianceLaw n) : Prop :=
  (∀ F : Field n, positiveSmooth F →
    round (fun x => √(avg P.K F x)) ≤ 2 * reduced (fun x => √(F x))) ∧
  (∀ f : Field n, ContDiff ℝ ∞ f → round (avg P.K f) ≤ 2 * reduced f)

def Projected : Prop := ∀ n : ℕ, 2 ≤ n → ∃ P : CovarianceLaw n, P.transfer

theorem CovarianceLaw.base {n : ℕ} (P : CovarianceLaw n) (hn : 2 ≤ n)
    (be : RoundBakryEmery) (pc : RoundPoincare) (projection : P.transfer) :
    (∀ F : Field n, positiveSmooth F →
      entropy (avg P.K F) ≤ ENNReal.ofReal (3*(Count n-1)/(3*Count n-5)) * production 0 F ∧
      ENNReal.ofReal (3*(Count n-1)/(3*Count n-5)) * production 0 F ≤ 3 * production 0 F) ∧
    (∀ f : Field n, ContDiff ℝ ∞ f →
      ENNReal.ofReal (variance (πN n) (avg P.K f)) ≤ ENNReal.ofReal (6*Count n/(3*Count n-4)) * reduced f ∧
      ENNReal.ofReal (6*Count n/(3*Count n-4)) * reduced f ≤ 3 * reduced f) := by
  have hm : 4 ≤ Count n := by unfold Count; exact_mod_cast (by omega : 4 ≤ n + 2)
  have hm1 : 0 < Count n - 1 := by linarith
  have hm4 : 0 < 3 * Count n - 4 := by linarith
  have hm5 : 0 < 3 * Count n - 5 := by linarith
  have hthree {a : ℝ} {D : ℝ≥0∞} (ha : a ≤ 3) :
      ENNReal.ofReal a * D ≤ 3 * D := by
    gcongr
    exact (ENNReal.ofReal_le_ofReal ha).trans (by norm_num)
  constructor
  · intro F hf
    let q := avg P.K F
    have hs := P.preserve_positive hf
    have hg := projection.1 F hf
    refine ⟨?_,hthree (by rw [div_le_iff₀ hm5]; linarith)⟩
    have hr : ContDiff ℝ ∞ (fun x => √(F x)) :=
      hf.1.sqrt fun x => (hf.2.1 x).ne'
    have hE := (quadratic_consequences (F := F) hr hr).2
    refine (be n hn q hs).trans ?_
    refine (mul_le_mul_right (hg.trans (mul_le_mul_right hE 2))
      (ENNReal.ofReal (6/(3*Count n-5)))).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 2
    ring
  · intro f hf
    let q := avg P.K f
    have hq := P.marginal f hf
    have hg := projection.2 f hf
    refine ⟨?_,hthree (by rw [div_le_iff₀ hm4]; linarith)⟩
    refine (pc n hn q hq.1).trans ((mul_le_mul_right hg _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by have := count_pos n; positivity)]
    apply le_of_eq
    congr 2
    ring

theorem base_estimates (be : RoundBakryEmery) (pc : RoundPoincare)
    (projection : Projected) : BaseEstimates := by
  intro n hn
  obtain ⟨P,hp⟩ := projection n hn
  have h := P.base hn be pc hp
  constructor
  · intro F hf
    exact ⟨_,P.marginal F hf.1,P.preserve_positive hf,hp.1 F hf,h.1 F hf⟩
  · intro f hf
    exact ⟨_,P.marginal f hf,h.2 f hf⟩

end Landau
