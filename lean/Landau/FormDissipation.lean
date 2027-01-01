-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RootDistance
public import Landau.Closed
public import Landau.EntropyFatou

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def rate (Q : Field n → ℝ≥0∞) (F : Field n) :=
  ENNReal.ofReal (4/Count n) * Q (fun x => √(F x))

def entropyLawAt (Q : Field n → ℝ≥0∞) (S : Flow n) (F : Field n) : Prop :=
  ∀ t : ℝ, 0 < t →
    entropy (S t F) + (∫⁻ r in Ioc 0 t, rate Q (S r F)) ≤ entropy F

theorem square_root_mem {F : Field n} (hf : Density (πN n) F) :
    MemLp (fun x => √(F x)) 2 (πN n) := by
  have hme : Measurable (fun x => √(F x)) := hf.meas.sqrt
  apply (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr
  apply (density_integrable hf).congr
  filter_upwards [hf.nonneg] with x hx
  exact (Real.sq_sqrt hx).symm

theorem rate_lsc {Q : Field n → ℝ≥0∞} (hq : lscForm Q) {F : ℕ → Field n} {G : Field n}
    (hf : ∀ k, Density (πN n) (F k)) (hg : Density (πN n) G)
    (h : Tendsto (fun k => eLpNorm (F k - G) 1 (πN n)) atTop (𝓝 0)) :
    rate Q G ≤ liminf (fun k => rate Q (F k)) atTop := by
  let f := fun k x => √(F k x)
  let g := fun x => √(G x)
  have hr : Tendsto (fun k => eLpNorm (f k - g) 2 (πN n)) atTop (𝓝 0) :=
    root_L2_of_L1 (fun k => (hf k).meas.aestronglyMeasurable)
      hg.meas.aestronglyMeasurable (fun k => (hf k).nonneg) hg.nonneg h
  have he := hq f g (fun k => square_root_mem (hf k)) (square_root_mem hg) hr
  unfold rate
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  exact mul_le_mul_right he _

theorem rate_singular (γ : ℝ) (F : Field n) :
    rate (form γ) F = production γ F := (production_form _ _).symm

end Landau
