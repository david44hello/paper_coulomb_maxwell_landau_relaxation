-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothTransfer
public import Landau.SevenLimit
public import Landau.GraphNorm
public import Landau.RegularLimit
public import Landau.AdjointDecay

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Maxwell graph approximation by strictly positive normalized squares.
No regularity or boundedness condition is imposed on the density. -/
theorem approximate (n : ℕ) : Approximable n := by
  intro F hf g hg
  obtain ⟨hf2,hg2,u,hu,conv,dr⟩ := hg
  let ε : ℕ → ℝ := fun k => ((k:ℝ)+1)⁻¹
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmass := norm_tendsto hf u hu hf2 conv ε he
  have hcost := cost_tendsto (g := g) u hu hg2 dr
  obtain ⟨s,hs,hconv⟩ := density_converges hf u conv ε he hmass
  let q k := regularDensity (u (s k)) (ε (s k))
  let d k := (normalizer (u (s k)) (ε (s k)))⁻¹ * (cost 0 (rotation (u (s k)))).toReal
  have hdata (k : ℕ) := normal_data (hu (s k)) (hε (s k))
  have hpos (k : ℕ) := (hdata k).1
  have hdn (k : ℕ) : 0 ≤ d k := mul_nonneg (inv_nonneg.mpr (hpos k).le) ENNReal.toReal_nonneg
  have hd (k : ℕ) : ENNReal.ofReal (d k) =
      ENNReal.ofReal ((normalizer (u (s k)) (ε (s k)))⁻¹) * cost 0 (rotation (u (s k))) := by
    have hfin := rotation_cost (g := rotation (u (s k)))
      (fun i j => shell_bounded (rotation_cont (hu (s k)) i j) 2)
    unfold d
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hpos k).le), ENNReal.ofReal_toReal hfin]
  refine ⟨q,d,hdn,?_,shell_lsc q F (fun k => (hdata k).2) hf hconv,?_,?_⟩
  · have h1 := (ENNReal.continuous_ofReal.tendsto _).comp
      ((hmass.comp hs.tendsto_atTop).inv₀ one_ne_zero)
    have h2 := hcost.comp hs.tendsto_atTop
    simp only [hd]
    simpa only [Function.comp_def, inv_one, ENNReal.ofReal_one, one_mul] using
      ENNReal.Tendsto.mul h1 (Or.inr (rotation_cost hg2)) h2 (Or.inr ENNReal.ofReal_ne_top)
  · intro C hn hl k
    rw [hd]
    exact bound_regular hn hl (hu (s k)) (hε (s k))
  · intro C R hn hl k
    subst n
    exact bound_seven_regular hl (hu (s k)) (hε (s k))

theorem maxwell_reduce {C : ℝ} (hc : 0 < C) (hs : smoothLSI C) :
    MaxwellLSI C := maxwell_of_smooth hc hs approximate

theorem seven_reduce {C R : ℝ} (hc : 0 < C) (hs : smoothSeven C R) :
    Seven C R := seven_of_smooth hc hs (approximate 5)

end Landau
