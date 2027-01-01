-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SevenFirst

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem seven_global (fib : SevenFiber) (P : CovarianceLaw 5) {F : Field 5}
    (hf : positiveSmooth F) {S : ℝ} (hs : 1 ≤ S) :
    7 * entropy F ≤ ENNReal.ofReal (H (πN 5) (avg P.K F) + 3*toll S) +
      ENNReal.ofReal (420/S) * reduced (fun x => √(F x)) +
      ENNReal.ofReal (10/S) *
        ∫⁻ x, ENNReal.ofReal (F x) / ENNReal.ofReal (collinearity x) ∂πN 5 := by
  have hq := P.preserve_positive hf
  have ht := toll_nonneg hs
  have hroot : ContDiff ℝ ∞ (fun x => √(F x)) := hf.1.sqrt fun x => (hf.2.1 x).ne'
  let f := fun x => displaced 0 (F x)
  let b := fun x => displaced (3*toll S) (avg P.K F x)
  let e := fun x => ENNReal.ofReal (reducedAt x (sphereGrad (fun y => √(F y)) x))
  let r := fun x => ENNReal.ofReal (F x) / ENNReal.ofReal (collinearity x)
  have hmf : Measurable f := (displaced_meas _).comp hf.2.2.meas
  have hmb : Measurable b := (displaced_meas _).comp hq.2.2.meas
  have hme : Measurable e := (reduced_continuous hroot).measurable.ennreal_ofReal
  have hmr : Measurable r := hf.2.2.meas.ennreal_ofReal.div
    (measurable_collinearity _).ennreal_ofReal
  rw [← displaced_zero hf,← displaced_integral hq (by positivity : 0 ≤ 3*toll S)]
  refine P.compare f b e r hmf hmb hme hmr _ _ ?_
  filter_upwards [P.spectral,P.support] with x hx hx'
  obtain ⟨C,hC,hthree⟩ := hx
  have hu := (spectrum_bounds C).2.2.1
  have he : avg P.K F x = rowAverage C F := by
    unfold avg rowAverage
    rw [← hthree _ hf.2.2.meas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (P.integrable x _ hf.1.continuous)
        (Eventually.of_forall fun x => (hf.2.1 x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (hf.2.1 x).le)]
  have hpen : avgNN P.K r x = ENNReal.ofReal (rowAverage C F / C.u) := by
    have hi := (P.integrable x _ hf.1.continuous).div_const C.u
    have hn : ∀ᵐ y ∂P.K x, 0 ≤ F y / C.u :=
      Eventually.of_forall fun y => div_nonneg (hf.2.1 y).le hu.le
    rw [← he,avg,← integral_div,ofReal_integral_eq_lintegral_ofReal hi hn]
    apply lintegral_congr_ae
    filter_upwards [hx'] with y hy
    unfold r
    rw [hy.2,← hC,ENNReal.ofReal_div_of_pos hu]
  rw [hpen]
  unfold avgNN b
  rw [hthree f hmf,hthree e hme,he]
  exact fib C F hf S hs

end Landau
