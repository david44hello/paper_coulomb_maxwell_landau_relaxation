-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ActPairing
public import Landau.ActSmooth
public import Landau.TangentDual
public import Landau.Projection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ} {U : ParticleOp n}

theorem act_shell (h : labelOrthogonal U) {x : Gas n} (hx : x ∈ shell n) :
    act U x ∈ shell n := by
  refine ⟨?_,(act_center_sum h x).trans hx.2⟩
  have he := act_pairing h x x
  simp only [real_inner_self_eq_norm_sq] at he
  exact he.trans hx.1

theorem act_tangent (h : labelOrthogonal U) {x w : Gas n} (hw : Tangent x w) :
    Tangent (act U x) (act U w) :=
  ⟨(act_center_sum h w).trans hw.1,(act_pairing h x w).trans hw.2⟩

theorem act_sub (U : ParticleOp n) (x y : Gas n) :
    act U (x-y) = act U x - act U y := by
  simpa only [neg_one_smul,sub_eq_add_neg] using act_linear U x y (-1)

theorem act_smul (U : ParticleOp n) (x : Gas n) (t : ℝ) :
    act U (t • x) = t • act U x := by
  have hz : act U (0 : Gas n) = 0 := by
    have h := act_sub U x x
    simpa using h
  simpa only [hz,zero_add] using act_linear U 0 x t

theorem act_eval_meas (x : Gas n) : Measurable (fun U : ParticleOp n => act U x) :=
  ((act_smooth n).continuous.comp (continuous_id.prodMk continuous_const)).measurable

theorem act_path (x w : Gas n) :
    ContDiff ℝ 1 (fun p : ℝ × ParticleOp n => act p.2 (x + p.1 • w)) := by
  have hp : ContDiff ℝ 1 (fun p : ℝ × ParticleOp n => (p.2,x + p.1 • w)) :=
    contDiff_snd.prodMk (contDiff_const.add (contDiff_fst.smul contDiff_const))
  exact ((act_smooth n).of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hp

theorem act_direction {f : Field n} (hf : ContDiff ℝ ∞ f)
    {x w : Gas n} (hw : Tangent x w) (h : labelOrthogonal U) :
    deriv (fun t : ℝ => f (act U (x+t • w))) 0 =
      ∑ i, inner ℝ (sphereGrad f (act U x) i) (act U w i) := by
  have hv : HasDerivAt (fun t : ℝ => act U (x+t • w)) (act U w) 0 := by
    simp_rw [act_linear]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (act U w)).const_add (act U x)
  have hd := (hf.differentiable (by simp) (act U (x+(0:ℝ) • w))).hasFDerivAt.comp_hasDerivAt 0 hv
  have he := hd.deriv
  simp only [zero_smul,add_zero,Function.comp_def] at he
  exact he.trans (tangent_derivative f (act_tangent h hw))

end Landau
