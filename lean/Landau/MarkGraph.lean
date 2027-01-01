-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth
public import Landau.Closed

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {γ : ℝ} {F : Field n}

theorem charge_graph (hg : γ ≤ 0) {d : ℝ} (hd : atCost γ F d) :
    ∃ g : Flux n, InGraph (fun x => √(F x)) g ∧ regularCost γ 1 g ≤ ENNReal.ofReal d := by
  have hne : Nonempty {g : Flux n // InGraph (fun x => √(F x)) g} := by
    by_contra! hz
    have hfin := hd.2
    rw [production,iInf_of_empty] at hfin
    exact ENNReal.ofReal_ne_top (top_unique hfin)
  obtain ⟨⟨g,hg'⟩⟩ := hne
  refine ⟨g,hg',?_⟩
  have hlim := cost_limit hg hg'.2.1
  have hcost : production γ F = cost γ g := by
    have hN := count_pos n
    rw [production_form,form_unique hg' (fun _ h => unique_rotation hg' h), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),show 4 / Count n * (Count n / 4) = 1 by field_simp,
      ENNReal.ofReal_one,one_mul]
  have hle := hd.2
  rw [hcost,hlim] at hle
  simpa only [Nat.cast_zero,zero_add,inv_one] using
    (le_iSup (fun k : ℕ => regularCost γ ((k:ℝ)+1)⁻¹ g) 0).trans hle

end Landau
