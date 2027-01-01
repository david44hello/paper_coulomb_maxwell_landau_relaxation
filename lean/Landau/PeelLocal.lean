-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelBulkMeasure
public import Landau.MarkIntegrable
public import Landau.MarkExcise
public import Landau.PeelLaw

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


theorem slow_nonnegative (hc : MarkCut L ψ) (u : Field n) (A : Finset (Idx n)) (x : Gas n) :
    0 ≤ slowCharge u ψ A x :=
  mul_nonneg (bulk_weight hc A x).1
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem local_integrate (hpol : Polar r ν) (hc : MarkCut L ψ) (hu : ContDiff ℝ ∞ u)
    (hd : Density (πN n) (squareData u)) {q : Idx n → Field n} (hp : Factor A q)
    (h : ∀ᵐ a ∂ν,
      avg r (fun x => bulk u ψ A x * log (bulk u ψ A x)) a ≤
      K * avg r (slowCharge u ψ A) a +
      5 * avg r (fun x => markEnergy A x * bulk u ψ A x) a +
      avg r (fun x => bulk u ψ A x * total A q x) a) :
    H (πN n) (bulk u ψ A) ≤ K * slowD u ψ A + 5 * obsCost u ψ A + scoreCost u ψ A q := by
  have hf : FiniteH (πN n) (squareData u) :=
    memLp_one_iff_integrable.mp (shell_bounded
      (Real.continuous_mul_log.comp (hu.continuous.pow 2)) 1)
  have hma := (bulk_data hc hu.continuous A).1
  obtain ⟨h0,e0⟩ := hpol.formula _ (hma.mul hma.log) (mark_integrable hc hd hf A)
  obtain ⟨hd',he',hs'⟩ := bulk_integrals hc hu hp
  obtain ⟨h1,e1⟩ := hpol.formula _ hd'.1 hd'.2
  obtain ⟨h2,e2⟩ := hpol.formula _ he'.1 he'.2
  obtain ⟨h3,e3⟩ := hpol.formula _ hs'.1 hs'.2
  have hw := integral_mono_ae h0 (((h1.const_mul K).add (h2.const_mul 5)).add h3) h
  rw [integral_add' ((h1.const_mul K).add (h2.const_mul 5)) h3,
    integral_add' (h1.const_mul K) (h2.const_mul 5),integral_const_mul,integral_const_mul,
    ← e0,← e1,← e2,← e3] at hw
  exact hw

theorem inactive_estimate (hc : MarkCut L ψ) (hl : 48 ≤ L) (hA : Count n/32 < A.card)
    (hu : Continuous u) (hK : 0 ≤ K) {q : Idx n → Field n} (hp : Factor A q) :
    H (πN n) (bulk u ψ A) ≤ K * slowD u ψ A + 5 * obsCost u ψ A + scoreCost u ψ A q := by
  rw [bulk,sector_empty hc hl A hA]
  have hb := (bulk_data hc hu A).2.2
  obtain ⟨_,ht⟩ := hp.total_box
  exact add_nonneg (add_nonneg (mul_nonneg hK (integral_nonneg (slow_nonnegative hc u A)))
    (mul_nonneg (by norm_num) (integral_nonneg fun x =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hb x).1)))
    (integral_nonneg fun x => mul_nonneg (hb x).1 (ht.bound x).1)

end Peel

end Landau
