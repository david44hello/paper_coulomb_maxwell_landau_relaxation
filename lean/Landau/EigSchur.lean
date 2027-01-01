-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem schur_graph (hp : CharIdentity a b c r s h L)
    (hL : Continuous L) (hb : Continuous b) (hc : Continuous c) (hh : Continuous h)
    (hm : minor b c h x (L x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, schur a b c r s h (y,L y) = 0 := by
  have hcont : Continuous (fun y => minor b c h y (L y)) := by
    unfold minor
    exact ((hL.sub hb).mul (hL.sub hc)).sub (hh.pow 2)
  have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have hne : ∀ᶠ y in 𝓝 x, minor b c h y (L y) ≠ 0 :=
    (hcont.isOpen_preimage _ hopen).mem_nhds hm
  filter_upwards [hne] with y hy
  simp only [schur]
  field_simp [hy]
  linear_combination hp y

end Variation

end Landau
