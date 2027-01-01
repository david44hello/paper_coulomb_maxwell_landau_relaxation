-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Invariant

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory

private theorem pn_norm (r : ℝ) (hr : r ^ 2 = 1 / 2) (t : V) :
    ((‖r • t‖ : ℝ) : ℂ) ^ 2 = ((‖t‖ : ℝ) : ℂ) ^ 2 / 2 := by
  have h : ‖r • t‖ ^ 2 = ‖t‖ ^ 2 / 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr]
    ring
  first
    | exact_mod_cast h
    | rw [← Complex.ofReal_pow, h, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_ofNat]

private theorem pn_char {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → V) (hX : Measurable X) (hlaw : P.map X = stdGaussian V)
    (r : ℝ) (hr : r ^ 2 = 1 / 2) (t : V) :
    charFun (P.map (fun ω => r • X ω)) t =
      Complex.exp (-(((‖t‖ : ℝ) : ℂ) ^ 2 / 2) / 2) := by
  have h1 : charFun (P.map (fun ω => r • X ω)) t = charFun (P.map X) (r • t) :=
    charFun_map_smul_comp hX.aemeasurable r t
  rw [h1, hlaw, charFun_stdGaussian, pn_norm r hr t]

private theorem pn_rotate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → V) (hX : Measurable X) (hY : Measurable Y)
    (hXl : P.map X = stdGaussian V) (hYl : P.map Y = stdGaussian V)
    (hind : IndepFun X Y P) (c : ℝ) (hc : c ^ 2 = 1 / 2) :
    MeasurePreserving (fun ω => c • (X ω - Y ω)) P (stdGaussian V) := by
  have hm : Measurable (fun ω => c • (X ω - Y ω)) := (hX.sub hY).const_smul c
  have hc' : (-c) ^ 2 = 1 / 2 := by rw [neg_sq, hc]
  have hm1 : AEMeasurable (fun ω => c • X ω) P := (hX.const_smul c).aemeasurable
  have hm2 : AEMeasurable (fun ω => (-c) • Y ω) P := (hY.const_smul (-c)).aemeasurable
  have hi : IndepFun (fun ω => c • X ω) (fun ω => (-c) • Y ω) P :=
    hind.comp (φ := fun v : V => c • v) (ψ := fun v : V => (-c) • v)
      (measurable_const_smul c) (measurable_const_smul (-c))
  have hadd : charFun (P.map (fun ω => c • X ω + (-c) • Y ω)) =
      charFun (P.map (fun ω => c • X ω)) * charFun (P.map (fun ω => (-c) • Y ω)) :=
    hi.charFun_map_fun_add_eq_mul hm1 hm2
  have he : (fun ω => c • (X ω - Y ω)) = fun ω => c • X ω + (-c) • Y ω := by
    funext ω
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  refine ⟨hm, ?_⟩
  haveI : IsFiniteMeasure (P.map (fun ω => c • (X ω - Y ω))) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [he, hadd, Pi.mul_apply, pn_char P X hX hXl c hc t, pn_char P Y hY hYl (-c) hc' t,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  ring

theorem normal_pair_mem {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (hi : MemLp (fun v : V => ‖v‖⁻¹) (5/2) (stdGaussian V)) :
    MemLp (fun x : Gas n => ‖x i - x j‖⁻¹) (5/2)
      (Measure.pi (fun _ : Idx n => stdGaussian V)) := by
  have hlaw : ∀ k : Idx n,
      (Measure.pi (fun _ : Idx n => stdGaussian V)).map (fun x : Gas n => x k) =
        stdGaussian V := fun k =>
    (measurePreserving_eval (fun _ : Idx n => stdGaussian V) k).map_eq
  have hmeas : ∀ k : Idx n, Measurable (fun x : Gas n => x k) := fun k =>
    measurable_pi_apply k
  have hI : iIndepFun (fun (k : Idx n) (x : Gas n) => x k)
      (Measure.pi (fun _ : Idx n => stdGaussian V)) :=
    iIndepFun_pi (μ := fun _ : Idx n => stdGaussian V)
      (X := fun (_ : Idx n) (v : V) => v) (fun _ => measurable_id.aemeasurable)
  have hind : IndepFun (fun x : Gas n => x i) (fun x : Gas n => x j)
      (Measure.pi (fun _ : Idx n => stdGaussian V)) := hI.indepFun hij
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = 1 / 2 := by
    refine ⟨Real.sqrt (1 / 2), Real.sqrt_pos.2 (by norm_num), ?_⟩
    exact Real.sq_sqrt (by norm_num)
  have hrot : MeasurePreserving (fun x : Gas n => c • (x i - x j))
      (Measure.pi (fun _ : Idx n => stdGaussian V)) (stdGaussian V) :=
    pn_rotate (Measure.pi (fun _ : Idx n => stdGaussian V))
      (fun x : Gas n => x i) (fun x : Gas n => x j) (hmeas i) (hmeas j)
      (hlaw i) (hlaw j) hind c hc
  have hcomp : MemLp (fun x : Gas n => ‖c • (x i - x j)‖⁻¹) (5/2)
      (Measure.pi (fun _ : Idx n => stdGaussian V)) :=
    hi.comp_measurePreserving hrot
  have hscaled : MemLp (fun x : Gas n => c * ‖c • (x i - x j)‖⁻¹) (5/2)
      (Measure.pi (fun _ : Idx n => stdGaussian V)) :=
    hcomp.const_mul c
  have he : (fun x : Gas n => ‖x i - x j‖⁻¹) =
      fun x : Gas n => c * ‖c • (x i - x j)‖⁻¹ := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hc0.ne', one_mul]
  rw [he]
  exact hscaled

end Landau
