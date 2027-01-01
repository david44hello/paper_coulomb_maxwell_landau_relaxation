-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem pairing_semigroup {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞} (hs : Generated Q S)
    {u v : Field n} (hu : MemLp u 2 (πN n)) (hv : MemLp v 2 (πN n))
    {s t : ℝ} (hs0 : 0 ≤ s) (ht : 0 ≤ t) :
    pairing (S (s+t) u) v = pairing (S s u) (S t v) := by
  letI := gas_probability n
  have hu₁ : Integrable u (πN n) := hu.integrable (by norm_num)
  have hsu : MemLp (S s u) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) s hs0 u hu).1
  unfold pairing
  rw [add_comm s t, ← hs.selfAdjoint t ht (S s u) v hsu hv]
  apply integral_congr_ae
  filter_upwards [hs.comp t s ht hs0 u hu₁] with x hx
  exact congrArg (fun a : ℝ => a * v x) hx

theorem pairing_mass {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞} (hs : Generated Q S)
    {u : Field n} (hu : MemLp u 2 (πN n)) {s : ℝ} (hs0 : 0 ≤ s) :
    (∫ x, S s u x ∂πN n) = ∫ x, u x ∂πN n := by
  letI := gas_probability n
  have h1 : MemLp (fun _ : Gas n => (1 : ℝ)) 2 (πN n) :=
    memLp_const 1
  calc
    (∫ x, S s u x ∂πN n) = ∫ x, S s u x * 1 ∂πN n := by
      simp only [mul_one]
    _ = ∫ x, u x * S s (fun _ => 1) x ∂πN n :=
      hs.selfAdjoint s hs0 u (fun _ => 1) hu h1
    _ = ∫ x, u x ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hs.one s hs0] with x hx
      change S s (fun _ => 1) x = 1 at hx
      simp only [hx, mul_one]

theorem pairing_error {n : ℕ} {v g w : Field n} {S : Flow n} {Q : Field n → ℝ≥0∞} {δ : ℝ}
    (hs : Generated Q S) (hd : 0 < δ) (hw : MemLp w 2 (πN n))
    (hv : MemLp v 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    pairing w (S δ v) = pairing w v + δ * (pairing w g + pairing w (stepError S v g δ)) := by
  have hsv : MemLp (S δ v) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) δ hd.le v hv).1
  have he : MemLp (stepError S v g δ) 2 (πN n) := by
    unfold stepError
    exact ((hsv.sub hv).const_smul (δ⁻¹)).sub hg
  have hwv : Integrable (fun x => w x * v x) (πN n) :=
    hw.integrable_mul hv
  have hwg : Integrable (fun x => w x * g x) (πN n) :=
    hw.integrable_mul hg
  have hwe : Integrable (fun x => w x * stepError S v g δ x) (πN n) :=
    hw.integrable_mul he
  have hsum : Integrable
      (fun x => w x * g x + w x * stepError S v g δ x) (πN n) :=
    hwg.add hwe
  have hscaled : Integrable
      (fun x => δ * (w x * g x + w x * stepError S v g δ x)) (πN n) :=
    hsum.const_mul δ
  unfold pairing
  rw [← integral_add hwg hwe, ← integral_const_mul, ← integral_add hwv hscaled]
  apply integral_congr_ae
  filter_upwards with x
  change w x * S δ v x = w x * v x +
    δ * (w x * g x + w x * (δ⁻¹ * (S δ v x - v x) - g x))
  field_simp [hd.ne'] <;> ring

end Landau
