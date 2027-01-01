-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Resolvent
public import Landau.RegularMono
public import Landau.RegularCosts

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem core_upper {n : ℕ} {γ ε t : ℝ} (hε : 0 < ε)
    {f : Field n} (u : ℝ → Field n)
    (hu : ∀ δ ∈ Ioc (0:ℝ) 1, Resolves (relaxedForm (ellipticCore γ ε δ)) t f (u δ))
    {g : Field n} (hg : ContDiff ℝ ∞ g) :
    limsup (fun δ => objective (relaxedForm (ellipticCore γ ε δ)) t f (u δ))
      (𝓝[>] (0:ℝ)) ≤ objective (regularForm γ ε) t f g := by
  have hgm : MemLp g 2 (πN n) := shell_bounded hg.continuous 2
  have hcore : Tendsto (fun δ : ℝ => ENNReal.ofReal t * ellipticCore γ ε δ g)
      (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal t * regularForm γ ε g)) :=
    ENNReal.Tendsto.const_mul (smooth_elliptic_limit hg)
      (Or.inr ENNReal.ofReal_ne_top)
  have hconst : Tendsto (fun _ : ℝ => eLpNorm (g - f) 2 (πN n) ^ 2)
      (𝓝[>] (0:ℝ)) (𝓝 (eLpNorm (g - f) 2 (πN n) ^ 2)) :=
    tendsto_const_nhds
  have hsum : Tendsto
      (fun δ : ℝ => eLpNorm (g - f) 2 (πN n) ^ 2 +
        ENNReal.ofReal t * ellipticCore γ ε δ g)
      (𝓝[>] (0:ℝ))
      (𝓝 (eLpNorm (g - f) 2 (πN n) ^ 2 +
        ENNReal.ofReal t * regularForm γ ε g)) :=
    hconst.add hcore
  have hlim : Tendsto (fun δ : ℝ => objective (ellipticCore γ ε δ) t f g)
      (𝓝[>] (0:ℝ)) (𝓝 (objective (regularForm γ ε) t f g)) := hsum
  have hle : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      objective (relaxedForm (ellipticCore γ ε δ)) t f (u δ) ≤
        objective (ellipticCore γ ε δ) t f g := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with δ hδ
    have hmin := (hu δ hδ).2.2 g hgm
    have hrelax : objective (relaxedForm (ellipticCore γ ε δ)) t f g ≤
        objective (ellipticCore γ ε δ) t f g :=
      add_le_add le_rfl (mul_le_mul' le_rfl (relaxed_on_core γ ε δ hg))
    exact (le_self_add.trans hmin).trans hrelax
  exact (limsup_le_limsup hle).trans_eq hlim.limsup_eq

end Landau
