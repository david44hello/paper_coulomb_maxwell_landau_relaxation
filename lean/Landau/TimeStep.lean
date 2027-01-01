-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem time_step {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} (hs : Generated Q S)
    {F G : Field n} (hf : MemLp F 2 (πN n)) (hg : MemLp G 2 (πN n))
    {s t : ℝ} (hs' : 0 ≤ s) (ht : 0 ≤ t) :
    increment S t (S s F) G = (∫ x, S s F x * G x ∂πN n) -
      (∫ x, S (s+t) F x * G x ∂πN n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hsf : MemLp (S s F) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) s hs' F hf).1
  have htsf : MemLp (S t (S s F)) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) t ht (S s F) hsf).1
  have h₁ : Integrable (fun x => S s F x * G x) (πN n) :=
    hsf.integrable_mul hg
  have h₂ : Integrable (fun x => S t (S s F) x * G x) (πN n) :=
    htsf.integrable_mul hg
  have hcomp : S (s+t) F =ᵐ[πN n] S t (S s F) := by
    rw [add_comm s t]
    exact hs.comp t s ht hs' F (hf.integrable (by norm_num))
  unfold increment
  simp only [sub_mul]
  rw [integral_sub h₁ h₂]
  apply congrArg (fun r : ℝ => (∫ x, S s F x * G x ∂πN n) - r)
  apply integral_congr_ae
  filter_upwards [hcomp] with x hx
  rw [hx]

end Landau
