-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TimeStep
public import Landau.SlopeFatou
public import Landau.SlopeLimit
public import Landau.TimeSlope
public import Landau.TimeAntitone
public import Landau.TimeMass
public import Landau.EntropyEnds
public import Landau.PairInequality
public import Landau.PairScalar
public import Landau.KeepFloor
public import Landau.LogMember
public import Landau.EntropyTangent

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {F : Field n}

def entropyCurve (S : Flow n) (F : Field n) (s : ℝ) := h (πN n) (S (max s 0) F)

/-- Freeze the tangent log at the time in question. The backward entropy
difference controls its derivative. The forward difference of the same
linear functional controls the quadratic form of the square root. -/
theorem rate_below_slope (theory : MarkovTheory) (hs : Generated Q S)
    (hd : Density (πN n) F) (hh : FiniteH (πN n) F) (hm : MemLp F 2 (πN n))
    (ha : awayZero F) (s : ℝ) (ht : 0 < s) :
    rate Q (S s F) ≤ liminf (fun r => pastSlope (entropyCurve S F) r s) (𝓝[>] (0:ℝ)) := by
  let G := fun x => log (S s F x)
  let P := fun t => ∫ x, S t F x * G x ∂πN n
  have hds := propagated_density hs hd ht.le
  have hms := (hs.contraction 2 (by norm_num) s ht.le F hm).1
  have has := keep_floor hs hd ha ht.le
  have hG : MemLp G 2 (πN n) := log_member hms has
  have hdif : DifferentiableAt ℝ P s := theory.differentiable hs F G hm hG s ht
  obtain ⟨hr,hl⟩ := time_slope hdif
  apply slope_lower (count_pos n) hl hr (theory.form_limit hs _ (square_root_mem hds))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr'
    have ht' : 0 ≤ s-r := sub_nonneg.mpr (le_of_lt hr')
    have he := entropy_tangent (propagated_density hs hd ht') hds
      (propagated_finite hs hd hh ht').1 (propagated_finite hs hd hh ht.le).1
      (hs.contraction 2 (by norm_num) _ ht' F hm).1 hG has
    unfold entropyCurve h
    rw [max_eq_left ht',max_eq_left ht.le,← sub_div,mul_div_cancel₀ _ (count_pos n).ne']
    exact he
  · filter_upwards [self_mem_nhdsWithin] with r hr'
    have hr0 : 0 < r := hr'
    have hpair := pair_inequality (theory.pair hs r hr0) hds hms hG has sqrt_log_pair
    rw [time_step hs hm hG ht.le hr0.le] at hpair
    exact hpair

theorem entropy_positive (theory : MarkovTheory) (hs : Generated Q S)
    (hd : Density (πN n) F) (hh : FiniteH (πN n) F) (hm : MemLp F 2 (πN n))
    (ha : awayZero F) : entropyLawAt Q S F := by
  intro t ht
  have hanti : Antitone (entropyCurve S F) := time_antitone hs hd hh
  have hzero (s : ℝ) (hs' : s ≤ 0) : entropyCurve S F s = entropyCurve S F 0 := by
    simp [entropyCurve,max_eq_right hs']
  have hle := slope_fatou hanti ht (fun _ hr ht' => slope_integral hanti hzero ht hr ht')
    (rate_below_slope theory hs hd hh hm ha)
  simp only [entropyCurve,max_self,max_eq_left ht.le,hs.start] at hle
  have hfin := propagated_finite hs hd hh ht.le
  exact entropy_ends hd (propagated_density hs hd ht.le) hh hfin.1 hle hfin.2

end Landau
