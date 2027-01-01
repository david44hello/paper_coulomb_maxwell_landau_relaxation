-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowSmooth
public import Landau.TowerBound
public import Landau.GapProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

set_option maxHeartbeats 400000 in
theorem regular_variance (pc : RowPoincare) (hs : RowSupport) (ha : SmoothAverages)
    (ht : ThreeSpheres) : RegularVariance := by
  intro n hn C hu f hf
  have h₀ : FrameList ([] : List (Row n)) := .nil
  obtain ⟨h₁,h₂⟩ := ha n hn C f hf
  let b := ∫ u, rowMeanOne C f u ∂rowLaw []
  let ψ := fun s : ℝ => ENNReal.ofReal ((s-b)^2)
  have hψ : Measurable ψ := ((measurable_id.sub measurable_const).pow_const _).ennreal_ofReal
  have hstep := telescope_rows C hf.continuous id hψ (1/((n:ℝ)-1)) (1/((n:ℝ)-2)) (by
    filter_upwards [hs n hn [] h₀] with u hu
    filter_upwards [hs n hn [u] (.single hu)] with v hv
    have h := pc n hn [u,v] (.pair hu hv) _ (assembly_smooth C hf u v) b
    norm_num only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero,
      Nat.cast_one,zero_add,show (1:ℝ)+1 = 2 by norm_num] at h
    exact h) (by
    filter_upwards [hs n hn [] h₀] with u hu
    have h := pc n hn [u] (.single hu) _ (h₂ u hu) b
    simp only [List.length_cons,List.length_nil,zero_add,Nat.cast_one] at h
    exact h)
  have htop : oneRow (fun u => ψ (rowMeanOne C f u)) ≤
      ENNReal.ofReal (1/(n:ℝ)) * oneRow (level1 C f id) := by
    have h := pc n hn [] h₀ _ h₁ b
    have hb : (∫ u, rowMeanOne C f u ∂rowLaw []) = b := rfl
    rw [hb,sub_self,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,zero_add,
      List.length_nil,Nat.cast_zero,sub_zero] at h
    exact h
  obtain ⟨h3,h2,h1⟩ := (ht n hn C).1 f hf
  have hc : Count n = (n:ℝ) + 2 := by simp [Count]
  rw [hc] at h3 h2 h1
  have hm : (4:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨b,hstep.trans ?_⟩
  exact (add_le_add (add_le_add htop le_rfl) le_rfl).trans (gap_rows hm hu h1 h2 h3)

end Landau
