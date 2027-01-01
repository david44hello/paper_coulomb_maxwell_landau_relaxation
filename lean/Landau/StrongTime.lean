-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LiftAction
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma time_sub {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f g : Field n} (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    S t (f - g) =ᵐ[πN n] S t f - S t g := by
  have hneg : Integrable ((-1 : ℝ) • g) (πN n) := hg.smul (-1 : ℝ)
  have hadd := hs.add t ht f ((-1 : ℝ) • g) hf hneg
  have hscale := hs.scale t ht (-1 : ℝ) g hg
  have hsplit : f - g = f + (-1 : ℝ) • g := by
    funext x
    simp [sub_eq_add_neg]
  rw [hsplit]
  filter_upwards [hadd, hscale] with x hx1 hx2
  rw [hx1, Pi.add_apply, hx2]
  simp [sub_eq_add_neg]

/-- A later start does not increase the L² increment over a step of length `d`. -/
private lemma time_step {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {F : Field n} (hf : MemLp F 2 (πN n))
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    eLpNorm (S (b + d) F - S b F) 2 (πN n) ≤ eLpNorm (S d F - F) 2 (πN n) := by
  haveI := gas_probability n
  have hstep : MemLp (S d F) 2 (πN n) := (hs.contraction 2 one_le_two d hd F hf).1
  have hint : Integrable F (πN n) := hf.integrable one_le_two
  have hstepInt : Integrable (S d F) (πN n) := hstep.integrable one_le_two
  have hcomp := hs.comp b d hb hd F hint
  have hsub := time_sub hs hb hstepInt hint
  have heq : S (b + d) F - S b F =ᵐ[πN n] S b (S d F - F) := by
    filter_upwards [hcomp, hsub] with x hx1 hx2
    rw [hx2]
    simp only [Pi.sub_apply]
    rw [hx1]
  rw [eLpNorm_congr_ae heq]
  exact (hs.contraction 2 one_le_two b hb (S d F - F) (hstep.sub hf)).2

/-- The L¹ distance of two times is bounded by the L² increment from time zero. -/
private lemma time_gap {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {F : Field n} (hf : MemLp F 2 (πN n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    eLpNorm (S a F - S b F) 1 (πN n) ≤ eLpNorm (S |a - b| F - F) 2 (πN n) := by
  haveI := gas_probability n
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
  rcases le_total b a with hba | hab
  · have hstep := time_step hs hf hb (sub_nonneg.mpr hba)
    rw [add_sub_cancel] at hstep
    rwa [abs_of_nonneg (sub_nonneg.mpr hba)]
  · have hstep := time_step hs hf ha (sub_nonneg.mpr hab)
    rw [add_sub_cancel] at hstep
    rwa [eLpNorm_sub_comm (S a F) (S b F), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]

/-- A right limit at zero, with the right value at zero, composed with the time gap. -/
private lemma time_limit {g : ℝ → ℝ≥0∞} (hzero : g 0 = 0)
    (hright : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0)) (t : ℝ) :
    Tendsto (fun r => g |max r 0 - max t 0|) (𝓝 t) (𝓝 0) := by
  have hwithin : ContinuousWithinAt g (Ioi (0:ℝ)) 0 := by
    change Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0))
    rw [hzero]
    exact hright
  have hclosed : Tendsto g (𝓝[Ici (0:ℝ)] 0) (𝓝 0) := by
    have hcont : Tendsto g (𝓝[Ici (0:ℝ)] 0) (𝓝 (g 0)) :=
      continuousWithinAt_Ioi_iff_Ici.mp hwithin
    rwa [hzero] at hcont
  have hgap : Tendsto (fun r : ℝ => |max r 0 - max t 0|) (𝓝 t) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => |max r 0 - max t 0|) :=
      ((continuous_id.max continuous_const).sub continuous_const).abs
    have hlim := hcont.tendsto t
    simpa only [sub_self, abs_zero] using hlim
  exact hclosed.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hgap, Eventually.of_forall fun r => mem_Ici.mpr (abs_nonneg _)⟩)

theorem strong_time {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} (hs : Generated Q S)
    {F : Field n} (hf : MemLp F 2 (πN n)) (t : ℝ) :
    Tendsto (fun r => eLpNorm (S (max r 0) F - S (max t 0) F) 1 (πN n))
      (𝓝 t) (𝓝 0) := by
  have hzero : eLpNorm (S 0 F - F) 2 (πN n) = 0 := by
    rw [hs.start F, sub_self]
    exact eLpNorm_zero
  have hlim := time_limit (g := fun d => eLpNorm (S d F - F) 2 (πN n))
    hzero (hs.strong F hf) t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le)
    (fun r => time_gap hs hf (le_max_right r 0) (le_max_right t 0))

end Landau
