-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HotGraph
public import Landau.HotEntropy
public import Landau.HotCost
public import Landau.HotInverse
public import Landau.Closure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem production_pull {μ ν : Measure (Gas n)} {A : Gas n → Gas n}
    (hp : MeasurePreserving A μ ν) (hs : ContDiff ℝ ∞ A)
    (hr : ∀ f : Field n, Differentiable ℝ f → ∀ x i j, rotation (f ∘ A) i j x = rotation f i j (A x))
    (F : Field n) :
    zeroProduction μ (F ∘ A) ≤ zeroProduction ν F := by
  unfold zeroProduction
  refine le_iInf fun g => ?_
  rw [← cost_pull hp g.property]
  exact iInf_le (fun G : {g : Flux n // graphFor μ (fun x => √((F ∘ A) x)) g} =>
    zeroCost μ G.val) ⟨_,graph_pull hp hs hr g.property⟩

theorem zero_identify (F : Field n) : zeroProduction (πN n) F = production 0 F := by
  simp only [zeroProduction,zeroCost,production,graphFor,InGraph,cost,pairWeight,
    zero_div,ENNReal.rpow_zero,one_mul]

theorem hot_production (u : V) {T : ℝ} (hT : 0 < T) (F : Field n) :
    zeroProduction (hotLaw n u T) F = production 0 (F ∘ affine u T) := by
  rw [← zero_identify]
  have h₁ := production_pull (hot_affine u T) (by unfold affine; fun_prop)
    (affine_rotation u hT) F
  have h₂ := production_pull (hot_cold u hT) (by unfold cold; fun_prop)
    (cold_rotation u hT) (F ∘ affine u T)
  have he : (F ∘ affine u T) ∘ cold u T = F := by
    funext x
    simp only [Function.comp_apply,inverse_cold u hT]
  rw [he] at h₂
  exact le_antisymm h₂ h₁

theorem hot_maxwell {C : ℝ} (hm : MaxwellLSI C) (hn : 4 ≤ n)
    (u : V) {T : ℝ} (hT : 0 < T) {F : Field n} (hf : Density (hotLaw n u T) F) :
    hotEntropy (hotLaw n u T) F ≤ ENNReal.ofReal C * zeroProduction (hotLaw n u T) F := by
  obtain ⟨hd,he⟩ := entropy_pull (hot_affine u T) hf
  rw [he,hot_production u hT]
  exact hm n hn u T hT _ hd

theorem hot_seven {C R : ℝ} (hc : 0 < C) (hs : Seven C R) (u : V)
    {F : Field 5} {e d γ : ℝ} (he : 0 < e) (hd : 0 ≤ d)
    (hf : Density (hotLaw 5 u (e/21)) F)
    (hp : ENNReal.ofReal ((2*e)^(-(|γ|/2))) * zeroProduction (hotLaw 5 u (e/21)) F ≤ ENNReal.ofReal d) :
    7 * hotEntropy (hotLaw 5 u (e/21)) F ≤ ENNReal.ofReal
      (C*d + |γ| * C/2 * log (2*e+1) + R + C * log 2) := by
  obtain ⟨h,h'⟩ := entropy_pull (hot_affine u (e/21)) hf
  rw [h']
  rw [hot_production u (by positivity : 0 < e/21)] at hp
  exact scaled_seven hc hs _ h he hd hp

end Landau
