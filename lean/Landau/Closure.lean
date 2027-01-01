-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Normalize
public import Landau.SevenScale

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Positive, smooth approximation with an actual convergent sequence of
upper bounds for the production, indexed by a graph representative. -/
def Approximable (n : ℕ) : Prop :=
  ∀ (F : Field n), Density (πN n) F → ∀ g : Flux n, InGraph (fun x => √(F x)) g →
    ∃ q : ℕ → Field n, ∃ d : ℕ → ℝ, (∀ k, 0 ≤ d k) ∧
      Tendsto (fun k => ENNReal.ofReal (d k)) atTop (𝓝 (cost 0 g)) ∧
      entropy F ≤ liminf (fun k => entropy (q k)) atTop ∧
      (∀ C : ℝ, 4 ≤ n → smoothLSI C → ∀ k,
        entropy (q k) ≤ ENNReal.ofReal C * ENNReal.ofReal (d k)) ∧
      (∀ C R : ℝ, n = 5 → smoothSeven C R → ∀ k,
        7 * entropy (q k) ≤ ENNReal.ofReal (C * log (1 + d k) + R))

theorem maxwell_of_smooth {C : ℝ} (hc : 0 < C) (h : smoothLSI C)
    (ha : ∀ n, Approximable n) : MaxwellLSI C := by
  intro n hn u T _ F hd
  apply (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
  apply le_iInf
  intro g
  apply (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mpr
  obtain ⟨q,d,_,conv,lower,ineq,_⟩ := ha n _ hd g.val g.property
  have ht : Tendsto (fun k => ENNReal.ofReal C * ENNReal.ofReal (d k)) atTop
      (𝓝 (ENNReal.ofReal C * cost 0 g.val)) := by
    exact ENNReal.Tendsto.const_mul conv (Or.inr ENNReal.ofReal_ne_top)
  refine lower.trans ?_
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (ineq C hn h))

/-- Seven-particle estimate at arbitrary positive internal energy.
Here d is any finite upper bound on the scaled production. -/
theorem scaled_seven {C R : ℝ} (hc : 0 < C) (hs : Seven C R)
    (F : Field 5) (hf : Density (πN 5) F) {e d γ : ℝ} (he : 0 < e) (hd : 0 ≤ d)
    (hp : ENNReal.ofReal ((2*e)^(-(|γ|/2))) * production 0 F ≤ ENNReal.ofReal d) :
    7 * entropy F ≤ ENNReal.ofReal
      (C*d + |γ| * C/2 * log (2*e+1) + R + C * log 2) := by
  have he' : 0 < 2*e := by positivity
  let a := (2*e)^(|γ|/2)
  have ha : 0 < a := Real.rpow_pos_of_pos he' _
  rw [Real.rpow_neg he'.le, ENNReal.ofReal_inv_of_pos ha] at hp
  have hbound : production 0 F ≤ ENNReal.ofReal (a*d) := by
    rw [ENNReal.ofReal_mul ha.le]
    exact (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top).mp (by rw [div_eq_mul_inv, mul_comm]; exact hp)
  have hlog := seven_scale (R := R) (γ := γ) hc he (mul_nonneg ha.le hd)
    (show C * log (1+a*d) + R ≤ C * log (1+a*d) + R from le_rfl)
  rw [Real.rpow_neg he'.le, inv_mul_cancel_left₀ ha.ne'] at hlog
  exact (hs F hf _ (mul_nonneg ha.le hd) hbound).trans (ENNReal.ofReal_le_ofReal hlog)

end Landau
