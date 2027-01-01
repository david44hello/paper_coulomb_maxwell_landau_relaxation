-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleAxes

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private def axesUnitFrames : Set (Fin 3 → V) :=
  Set.pi Set.univ (fun _ => Metric.sphere (0 : V) 1)

private theorem axesUnitFrames_compact : IsCompact axesUnitFrames := by
  unfold axesUnitFrames
  apply isCompact_univ_pi
  intro i
  exact isCompact_sphere (0 : V) 1

private theorem axes_uniform_gap (f : Fin 3 → ℝ) (hd : StrictAnti f)
    (hf : 0 < f 2) :
    ∃ k : ℕ, (∀ a b, a < b → 1 / ((k : ℝ) + 1) ≤ f a - f b) ∧
      1 / ((k : ℝ) + 1) ≤ f 2 := by
  have h01 : f 1 < f 0 := hd (by decide : (0 : Fin 3) < 1)
  have h12 : f 2 < f 1 := hd (by decide : (1 : Fin 3) < 2)
  have hmin : 0 < min (f 2) (min (f 0 - f 1) (f 1 - f 2)) :=
    lt_min hf (lt_min (sub_pos.mpr h01) (sub_pos.mpr h12))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hmin
  obtain ⟨hk2, hk'⟩ := lt_min_iff.mp hk
  obtain ⟨hk01, hk12⟩ := lt_min_iff.mp hk'
  refine ⟨k, ?_, hk2.le⟩
  intro a b hab
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hk01.le
  · exact hk01.le.trans (sub_le_sub_left h12.le _)
  · exact hk12.le

private theorem axes_spatialRow_continuous (n : ℕ) (a : Fin 3) :
    Continuous (fun p : Gas n × (Fin 3 → V) => spatialRow p.1 (p.2 a)) := by
  let L : (Idx n → ℝ) →ₗ[ℝ] Row n :=
    { toFun := fun u => WithLp.toLp 2 u
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Continuous (fun p : Gas n × (Fin 3 → V) => p.2 a) :=
    (continuous_apply a).comp continuous_snd
  have hx (i : Idx n) : Continuous (fun p : Gas n × (Fin 3 → V) => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hc : Continuous (fun p : Gas n × (Fin 3 → V) =>
      fun i : Idx n => inner ℝ (p.2 a) (p.1 i)) :=
    continuous_pi fun i => he.inner (hx i)
  exact L.continuous_of_finiteDimensional.comp hc

private def axesConditions (n k : ℕ) : Set (Gas n × (Fin 3 → V)) :=
  {p | (∀ a b, a ≠ b → inner ℝ (p.2 a) (p.2 b) = 0) ∧
    (∀ a b, a ≠ b →
      inner ℝ (spatialRow p.1 (p.2 a)) (spatialRow p.1 (p.2 b)) = 0) ∧
    (∀ a b, a < b → 1 / ((k : ℝ) + 1) ≤
      ‖spatialRow p.1 (p.2 a)‖ ^ 2 - ‖spatialRow p.1 (p.2 b)‖ ^ 2) ∧
    1 / ((k : ℝ) + 1) ≤ ‖spatialRow p.1 (p.2 2)‖ ^ 2}

private theorem axesConditions_closed (n k : ℕ) :
    IsClosed (axesConditions n k) := by
  have he (a : Fin 3) : Continuous (fun p : Gas n × (Fin 3 → V) => p.2 a) :=
    (continuous_apply a).comp continuous_snd
  have hr := axes_spatialRow_continuous n
  simp only [axesConditions, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => ?_
    exact isClosed_eq ((he a).inner (he b)) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => ?_
    exact isClosed_eq ((hr a).inner (hr b)) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const
      (((hr a).norm.pow 2).sub ((hr b).norm.pow 2))
  · exact isClosed_le continuous_const ((hr 2).norm.pow 2)

private def axesPiece (n k m : ℕ) : Set (Gas n) :=
  Prod.fst '' (((Metric.closedBall (0 : Gas n) (m : ℝ)) ×ˢ axesUnitFrames) ∩
    axesConditions n k)

private theorem axesPiece_compact (n k m : ℕ) :
    IsCompact (axesPiece n k m) := by
  have hb := isCompact_closedBall (0 : Gas n) (m : ℝ)
  have hp := hb.prod axesUnitFrames_compact
  exact (hp.inter_right (axesConditions_closed n k)).image continuous_fst

private theorem axes_union (n : ℕ) :
    {x : Gas n | Nonempty (Axes x)} = ⋃ k : ℕ, ⋃ m : ℕ, axesPiece n k m := by
  ext x
  constructor
  · rintro ⟨A⟩
    obtain ⟨k, hgap, hfull⟩ :=
      axes_uniform_gap (fun a => ‖spatialRow x (A.e a)‖ ^ 2) A.desc A.full
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hball : x ∈ Metric.closedBall (0 : Gas n) (m : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hm.le
    have he : A.e ∈ axesUnitFrames := by
      intro a _
      show A.e a ∈ Metric.sphere (0 : V) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact A.ortho.1 a
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
    refine ⟨(x, A.e), ⟨⟨hball, he⟩, ?_, A.diag, hgap, hfull⟩, rfl⟩
    intro a b hab
    exact A.ortho.2 hab
  · intro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hk
    rcases hm with ⟨⟨y, e⟩, ⟨⟨_, he⟩, hg, hd, hs, hf⟩, hy⟩
    change y = x at hy
    subst y
    have hunit : ∀ a, ‖e a‖ = 1 := by
      intro a
      have ha : e a ∈ Metric.sphere (0 : V) 1 := he a (Set.mem_univ a)
      simpa only [Metric.mem_sphere, dist_zero_right] using ha
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine ⟨⟨e, ⟨hunit, ?_⟩, ?_, ?_, hd⟩⟩
    · intro a b hab
      exact hg a b hab
    · intro a b hab
      exact sub_pos.mp (hpos.trans_le (hs a b hab))
    · exact hpos.trans_le hf

theorem axes_measurable (n : ℕ) : MeasurableSet {x : Gas n | Nonempty (Axes x)} := by
  rw [axes_union n]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun m =>
    (axesPiece_compact n k m).isClosed.measurableSet

end Landau
