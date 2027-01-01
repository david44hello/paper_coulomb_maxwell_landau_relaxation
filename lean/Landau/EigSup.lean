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

theorem sup_continuous {F : Gas n → V → ℝ}
    (hc : Continuous (fun p : Gas n × V => F p.1 p.2)) :
    Continuous (fun x => ⨆ u : {v : V // ‖v‖ = 1}, F x u.val) := by
  let S : Set V := {v | ‖v‖ = 1}
  have hS : IsCompact S := by
    have heq : S = Metric.sphere (0 : V) 1 := by
      ext v
      simp [S, Metric.mem_sphere]
    rw [heq]
    exact isCompact_sphere _ _
  have hne : S.Nonempty := by
    exact ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [S]⟩
  have hmax (z : Gas n) :
      ∃ u : S, (⨆ v : S, F z v.val) = F z u.val ∧
        ∀ v : S, F z v.val ≤ F z u.val := by
    have hz : Continuous (fun w : V => F z w) :=
      hc.comp (show Continuous (fun w : V => (z, w)) from
        continuous_const.prodMk continuous_id)
    obtain ⟨w, hw, htop⟩ := hS.exists_isMaxOn hne hz.continuousOn
    have hle : ∀ v : S, F z v.val ≤ F z w := by
      intro v
      first
      | exact htop v.property
      | exact htop v.val v.property
    have hg : IsGreatest (Set.range (fun v : S => F z v.val)) (F z w) := by
      refine ⟨⟨⟨w, hw⟩, rfl⟩, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact hle v
    exact ⟨⟨w, hw⟩, hg.csSup_eq, hle⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hK := (isCompact_closedBall x 1).prod hS
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro y hy
  obtain ⟨hyδ, hy1⟩ := lt_min_iff.mp hy
  have hclose (u : S) : |F y u.val - F x u.val| < ε := by
    have hym : (y, u.val) ∈ Metric.closedBall x 1 ×ˢ S :=
      ⟨Metric.mem_closedBall.mpr hy1.le, u.property⟩
    have hxm : (x, u.val) ∈ Metric.closedBall x 1 ×ˢ S :=
      ⟨Metric.mem_closedBall.mpr (by simp), u.property⟩
    have hd : dist (y, u.val) (x, u.val) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hyδ
    rw [← Real.dist_eq]
    first
    | exact hdist (y, u.val) hym (x, u.val) hxm hd
    | exact hdist (y, u.val) (x, u.val) hym hxm hd
  obtain ⟨u, hu, hu'⟩ := hmax x
  obtain ⟨v, hv, hv'⟩ := hmax y
  change dist (⨆ w : S, F y w.val) (⨆ w : S, F x w.val) < ε
  rw [hv, hu, Real.dist_eq, abs_lt]
  constructor
  · linarith only [(abs_lt.mp (hclose u)).1, hv' u]
  · linarith only [(abs_lt.mp (hclose v)).2, hu' v]

end Variation

end Landau
