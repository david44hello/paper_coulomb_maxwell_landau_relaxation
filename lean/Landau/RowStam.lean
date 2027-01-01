-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DisplacedScale
public import Landau.SphereStam
public import Landau.StamScaling

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

def RowStep : Prop :=
  ∀ {L : List (Row 5)}, FrameList L → ∀ {g}, RowSmooth L g → (∀ x, 0 < g x) →
    ∀ {q S c u P : ℝ}, (∫ x, g x ∂rowLaw L) = q → 1 ≤ S → 0 ≤ c →
    0 < u → u ≤ 1 → 0 ≤ P → q/u ≤ q+P →
    (∫⁻ x, displaced c (g x) ∂rowLaw L) ≤ displaced (c+toll S) q +
      ENNReal.ofReal (10/S) * (ENNReal.ofReal u *
        ∫⁻ x, rowSlope L x (fun y => √(g y)) ∂rowLaw L) +
      ENNReal.ofReal (10/S) * ENNReal.ofReal P


theorem row_step (sob : RowPowerSobolev) : RowStep := by
  intro L hl g hg hp q S c u P hm hs hc hu hu' hP hr
  have := row_probability L
  have hμ := supported_rows 5 (by norm_num)
  have hgc := hg.2.continuousOn
  have hi := row_of_smooth supported_rows (by norm_num) hl hgc
  have hq := (positive_integral hi hp).trans_eq hm
  have hS : 0 < S := by linarith
  let D := ∫⁻ x, rowSlope L x (fun y => √(g y)) ∂rowLaw L
  by_cases htop : D = ⊤
  · have h10 : 0 < 10/S := by positivity
    change _ ≤ _ + ENNReal.ofReal (10/S) * (ENNReal.ofReal u * D) + _
    rw [htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hu).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr h10).ne',add_top,top_add]
    exact le_top
  let d := (5:ℝ)-L.length
  have hd : 3 ≤ d := (row_length hl).1
  have hd' : d ≤ 5 := (row_length hl).2
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d-2 := by linarith
  let ρ := fun x => g x/q
  have hρ : Density (rowLaw L) ρ := by
    refine ⟨hg.1.div_const _,Eventually.of_forall fun x => div_nonneg (hp x).le hq.le,?_⟩
    unfold ρ
    rw [integral_div,hm,div_self hq.ne']
  have hρp (x) : 0 < ρ x := div_pos (hp x) hq
  have hρc : ContinuousOn ρ (rowSphere L) := hgc.div_const _
  have he := row_of_smooth supported_rows (by norm_num) hl (eta_cont hρc hρp)
  have hip := row_of_smooth supported_rows (by norm_num) hl
    (hρc.rpow_const (p := d/(d-2)) (fun _ _ => Or.inr (by positivity)))
  have hD : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  have hsob := sob L hl g hg hp q D.toReal hm hq hD (ENNReal.ofReal_toReal htop).ge
  have hh := sphere_stam hρ hρp he hd (by positivity : 0 ≤ 4/(d*(d-2))/q*D.toReal)
    hip hsob
  have hsc := stam_scaling hd hd' hq hD hs hu hu' rfl hh
  have hbound := displaced_scale hq hc hs hD hu hP hr hsc
  rw [ENNReal.ofReal_toReal htop] at hbound
  have hiη := row_of_smooth supported_rows (by norm_num) hl (eta_cont hgc hp)
  have hi' : Integrable (fun x => eta (g x) + c*g x) (rowLaw L) :=
    hiη.add (hi.const_mul c)
  have hnn : ∀ᵐ x ∂rowLaw L, 0 ≤ eta (g x) + c*g x := Eventually.of_forall fun x =>
    add_nonneg (eta_nonnegative (hp x).le) (mul_nonneg hc (hp x).le)
  unfold displaced
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hnn,
    integral_add hiη (hi.const_mul c),integral_const_mul, hm,eta_average hi hp hm hq he]
  exact hbound

end Landau
