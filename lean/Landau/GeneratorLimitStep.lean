-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

theorem step_increment (hu : Generated Q U) (hs : 0 ≤ s) (hh : 0 < h)
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) (hG : MemLp G 2 (πN n)) :
    U (s+h) f - U s f - h • g =ᵐ[πN n]
      h • (U s (stepError U f G h) + U s (G-g) + (U s g - g)) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hfi : Integrable f (πN n) := hf.integrable hp
  have hgi : Integrable g (πN n) := hg.integrable hp
  have hGi : Integrable G (πN n) := hG.integrable hp
  have hUh : Integrable (U h f) (πN n) :=
    (hu.contraction 2 hp h hh.le f hf).1.integrable hp
  have hdiff : Integrable (U h f - f) (πN n) := hUh.sub hfi
  have hquot : Integrable (h⁻¹ • (U h f - f)) (πN n) :=
    hdiff.const_mul h⁻¹
  have herr : Integrable (stepError U f G h) (πN n) :=
    hquot.sub hGi
  have h₁ := hu.add s hs (stepError U f G h) G herr hGi
  have h₂ := hu.add s hs (G - g) g (hGi.sub hgi) hgi
  rw [show stepError U f G h + G = h⁻¹ • (U h f - f) by
    unfold stepError
    exact sub_add_cancel _ _] at h₁
  rw [sub_add_cancel] at h₂
  have h₃ := hu.scale s hs h⁻¹ (U h f - f) hdiff
  have h₄ := hu.add s hs (U h f) (-f) hUh hfi.neg
  rw [← sub_eq_add_neg] at h₄
  have h₅ := hu.scale s hs (-1 : ℝ) f hfi
  simp only [neg_one_smul] at h₅
  have h₆ := hu.comp s h hs hh.le f hfi
  filter_upwards [h₁, h₂, h₃, h₄, h₅, h₆] with x e₁ e₂ e₃ e₄ e₅ e₆
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul] at e₁ e₂ e₃ e₄ e₅ ⊢
  rw [e₂, e₃, e₄, e₅, ← e₆] at e₁
  calc
    _ = h * (h⁻¹ * (U (s+h) f x + -U s f x)) - h * g x := by
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul,
        sub_eq_add_neg (U (s+h) f x) (U s f x)]
    _ = _ := by
      rw [e₁]
      ring

end GeneratorLimit

end Landau
