-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GapProof
public import Landau.EtaBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def entropyAtom (F : Field n) (x : Gas n) : ℝ≥0∞ :=
  ENNReal.ofReal (eta (F x) / Count n)

def linePenalty (F : Field n) : Gas n → ℝ≥0∞ :=
  (nearLine n).indicator fun y => ENNReal.ofReal ((√(F y)-1)^2) / ENNReal.ofReal (collinearity y)

def rowAverage (C : Spectrum) (F : Field n) : ℝ :=
  (three fun u v w => ENNReal.ofReal (F (assemble C u v w))).toReal

/-- The estimate on a single regular covariance for the first logarithmic
Sobolev theorem, with no reference to the measure on covariance matrices. -/
def RegularEntropy : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ C : Spectrum, ∀ F : Field n, positiveSmooth F →
    three (fun u v w => entropyAtom F (assemble C u v w)) ≤
      ENNReal.ofReal (eta (rowAverage C F) / Count n) +
      ENNReal.ofReal (1224 / Count n) * fiberEnergy C (fun x => √(F x)) +
      ENNReal.ofReal 56 * three (fun u v w => linePenalty F (assemble C u v w))

theorem atom_measurable {F : Field n} (hf : positiveSmooth F) : Measurable (entropyAtom F) := by
  have hm := hf.2.2.meas
  exact (((hm.mul hm.log).sub hm).add measurable_const).div_const (Count n)
    |>.ennreal_ofReal

theorem penalty_measurable {F : Field n} (hf : positiveSmooth F) : Measurable (linePenalty F) := by
  have hsq : Measurable (fun x => (√(F x)-1)^2) :=
    ((hf.1.continuous.sqrt.sub continuous_const).pow 2).measurable
  exact (hsq.ennreal_ofReal.div (measurable_collinearity n).ennreal_ofReal).indicator
    (nearLine_meas n)

theorem smooth_finite {F : Field n} (hf : positiveSmooth F) : FiniteH (πN n) F := by
  have := gas_probability n
  have h : Continuous (fun x => F x * log (F x)) :=
    hf.1.continuous.mul (hf.1.continuous.log fun x => (hf.2.1 x).ne')
  exact (shell_bounded h 1).integrable le_rfl

theorem atom_integral {F : Field n} (hf : positiveSmooth F) :
    (∫⁻ x, entropyAtom F x ∂πN n) = entropy F := by
  have hv := smooth_finite hf
  have hd := eta_data hf.2.2 hv
  have hn := count_pos n
  have hi : Integrable (fun x => eta (F x) / Count n) (πN n) := hd.1.div_const _
  have hp : ∀ᵐ x ∂πN n, 0 ≤ eta (F x) / Count n :=
    Eventually.of_forall fun x => div_nonneg (eta_nonnegative (hf.2.1 x).le) hn.le
  unfold entropyAtom entropy h
  rw [if_pos hv, ← ofReal_integral_eq_lintegral_ofReal hi hp, integral_div, hd.2.2]

theorem regular_entropy_transfer (h : RegularEntropy)
    (P : CovarianceLaw n) (hn : 4 ≤ n) {F : Field n} (hf : positiveSmooth F) :
    entropy F ≤ entropy (avg P.K F) +
      ENNReal.ofReal (1224 / Count n) * reduced (fun x => √(F x)) +
      ENNReal.ofReal 56 * collinearL2 F := by
  have hq := P.preserve_positive hf
  have hs : ContDiff ℝ ∞ (fun x => √(F x)) := hf.1.sqrt fun x => (hf.2.1 x).ne'
  let W := fun y => ENNReal.ofReal (reducedAt y (sphereGrad (fun x => √(F x)) y))
  have hW : Measurable W := (reduced_continuous hs).measurable.ennreal_ofReal
  have hpen : (∫⁻ x, linePenalty F x ∂πN n) = collinearL2 F := by
    unfold linePenalty
    rw [lintegral_indicator (nearLine_meas n)]
    rfl
  rw [← atom_integral hf, ← atom_integral hq, ← hpen]
  refine P.compare (entropyAtom F) (entropyAtom (avg P.K F)) W (linePenalty F)
    (atom_measurable hf) (atom_measurable hq) hW (penalty_measurable hf) _ _ ?_
  filter_upwards [P.spectral] with x hx
  obtain ⟨C,_,hc⟩ := hx
  have he : avg P.K F x = rowAverage C F := by
    unfold avg rowAverage
    rw [← hc _ hf.2.2.meas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (P.integrable x _ hf.1.continuous)
        (Eventually.of_forall fun x => (hf.2.1 x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (hf.2.1 x).le)]
  unfold avgNN
  rw [hc _ (atom_measurable hf), hc _ hW, hc _ (penalty_measurable hf)]
  have ha : entropyAtom (avg P.K F) x = ENNReal.ofReal (eta (rowAverage C F) / Count n) := by
    unfold entropyAtom
    rw [he]
  rw [ha]
  exact h n hn C F hf

end Landau
