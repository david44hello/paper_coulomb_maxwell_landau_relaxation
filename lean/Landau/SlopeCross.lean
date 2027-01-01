-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

private lemma increment_pairing_sub (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    {h : ℝ} (hh : 0 ≤ h) :
    increment S h f g = pairing f g - pairing (S h f) g := by
  have hsf := (hs.contraction 2 (by norm_num) h hh f hf).1
  have hi : Integrable (fun x => f x * g x) (πN n) :=
    hf.integrable_mul hg
  have hj : Integrable (fun x => S h f x * g x) (πN n) :=
    hsf.integrable_mul hg
  unfold increment pairing
  simp only [sub_mul]
  exact integral_sub hi hj

theorem cross_step (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hu : MemLp u 2 (πN n)) (ht : 0 < t) {h : ℝ} (hh : 0 < h) :
    increment S h f (S t u) / h = -rightSlope (scalar S f u) t h ∧
    increment S h (S t u) (S t u) / h = -rightSlope (scalar S u u) (t+t) h := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have htu : MemLp (S t u) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) t ht.le u hu).1
  have ha : pairing f (S t u) = pairing (S t f) u :=
    (hs.selfAdjoint t ht.le f u hf hu).symm
  have hb : pairing (S h f) (S t u) = pairing (S (t + h) f) u := by
    rw [add_comm t h, pairing_semigroup hs hf hu hh.le ht.le]
  have hc : pairing (S t u) (S t u) = pairing (S (t + t) u) u :=
    (pairing_semigroup hs hu hu ht.le ht.le).symm
  have hd : pairing (S h (S t u)) (S t u) =
      pairing (S (t + t + h) u) u := by
    rw [show t + t + h = (h + t) + t by ring,
      pairing_semigroup hs hu hu (add_nonneg hh.le ht.le) ht.le]
    have hu₁ : Integrable u (πN n) := hu.integrable (by norm_num)
    unfold pairing
    apply integral_congr_ae
    filter_upwards [hs.comp h t hh.le ht.le u hu₁] with x hx
    exact congrArg (fun a : ℝ => a * S t u x) hx.symm
  constructor
  · unfold rightSlope scalar
    rw [increment_pairing_sub hs hf htu hh.le, ha, hb]
    ring
  · unfold rightSlope scalar
    rw [increment_pairing_sub hs htu htu hh.le, hc, hd]
    ring

end FormSlope

end Landau
