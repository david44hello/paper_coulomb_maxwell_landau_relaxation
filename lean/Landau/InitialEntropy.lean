-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem initial_dissipation {γ : ℝ} {f : ℝ → V → ℝ} (h : InitialDissipation γ f) :
    NLcurve γ f ∧ AntitoneOn (fun t => extendedH (f t)) (Ici 0) := by
  have ha : AntitoneOn (fun t => extendedH (f t)) (Ici 0) := by
    intro s hs t _ hst
    rcases hst.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact le_self_add.trans (h.2.2 s t hs hlt)
  have hi (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun v => f t v * log (f t v / maxwellian v)) := by
    have hh : extendedH (f t) ≠ ⊤ :=
      ne_top_of_le_ne_top h.2.1 (ha (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht)
    by_contra hm
    exact hh (by simp [extendedH,hm])
  refine ⟨⟨?_,?_⟩,ha⟩
  · intro t ht
    obtain ⟨hd,hf,hp,he⟩ := h.1 t ht
    exact ⟨hd,hf,hp,he,hi t ht⟩
  · intro s t hs hst
    simpa only [extendedH,ite_eq_left (hi s hs),ite_eq_left (hi t (hs.trans hst.le))] using
      h.2.2 s t hs hst

end Landau
