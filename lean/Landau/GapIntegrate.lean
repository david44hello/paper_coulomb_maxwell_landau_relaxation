-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame
public import Landau.Closed

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma gap_collinear_open (n : ℕ) :
    IsOpen {x : Gas n | collinearity x < 1/100} := by
  let U := {v : V // ‖v‖ = 1}
  letI : Nonempty U :=
    ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩⟩
  let q : Gas n → U → ℝ := fun x e =>
    (∑ i, inner ℝ (x i) e.val ^ 2) / Count n
  have hb (x : Gas n) : BddAbove (Set.range (q x)) := by
    refine ⟨energy x / Count n, ?_⟩
    rintro _ ⟨e, rfl⟩
    change (∑ i, inner ℝ (x i) e.val ^ 2) / Count n ≤ energy x / Count n
    refine div_le_div_of_nonneg_right ?_ (count_pos n).le
    unfold energy
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : |inner ℝ (x i) e.val| ≤ ‖x i‖ := by
      simpa only [e.property, mul_one] using
        abs_real_inner_le_norm (x i) e.val
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change 1 - (⨆ e : U, q x e) / 3 < (1 : ℝ) / 100 at hx
  have hex : ∃ e : U, (297 : ℝ) / 100 < q x e := by
    by_contra! hall
    have hle : (⨆ e : U, q x e) ≤ (297 : ℝ) / 100 := ciSup_le hall
    linarith only [hx, hle]
  obtain ⟨e, he⟩ := hex
  have hct_aux (v : V) :
      Continuous (fun y : Gas n =>
        (∑ i, inner ℝ (y i) v ^ 2) / Count n) := by
    fun_prop
  have hct : Continuous (fun y : Gas n => q y e) :=
    hct_aux e.val
  have hop : IsOpen {y : Gas n | (297 : ℝ) / 100 < q y e} :=
    isOpen_lt continuous_const hct
  refine Filter.mem_of_superset (hop.mem_nhds he) ?_
  intro y hy
  change (297 : ℝ) / 100 < q y e at hy
  change 1 - (⨆ a : U, q y a) / 3 < (1 : ℝ) / 100
  have hle : q y e ≤ ⨆ a : U, q y a := le_ciSup (hb y) e
  linarith only [hy, hle]

private lemma gap_cutoff_le {n : ℕ} (F : Field n)
    {χ : ℝ → ℝ} (hc : Cutoff (1/100) χ)
    (hcol : ∀ x ∈ shell n, 0 ≤ collinearity x) :
    collinearL2 F ≤ singularMass (fun x => √(F x) - 1) χ := by
  let s : Set (Gas n) := {v | collinearity v < 1/100}
  have hs : MeasurableSet s := (gap_collinear_open n).measurableSet
  have hshell : ∀ᵐ x ∂(πN n).restrict s, x ∈ shell n :=
    ae_restrict_of_ae (gas_shell n)
  unfold collinearL2 singularMass
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal (χ (collinearity x) * (√(F x) - 1)^2) /
        ENNReal.ofReal (collinearity x) ∂πN n := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs, hshell] with x hx hsh
      have hx' : collinearity x < 1/100 := hx
      have hcut : χ (collinearity x) = 1 :=
        hc.2.2.2.2.1 (collinearity x) ⟨hcol x hsh, hx'.le⟩
      simp only [hcut, one_mul]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

private lemma gap_reduced_sub_one {n : ℕ} {f : Field n}
    (hf : ContDiff ℝ ∞ f) :
    reduced (fun x => f x - 1) = reduced f := by
  have hgrad : grad (fun x => f x - 1) = grad f := by
    funext x
    have hd : fderiv ℝ (fun y => f y - 1) x = fderiv ℝ f x :=
      (((hf.differentiable (by simp)) x).hasFDerivAt.sub_const (1 : ℝ)).fderiv
    let G : (Gas n →L[ℝ] ℝ) → Gas n := fun D i =>
      WithLp.toLp 2 fun k =>
        D (Pi.single i (EuclideanSpace.single k 1))
    exact congrArg G hd
  exact congrArg (fun g : Gas n → Gas n =>
    ∫⁻ x, ENNReal.ofReal (reducedAt x (tangentPart x (g x))) ∂πN n) hgrad

private lemma gap_shifted_integral {n : ℕ} {f : Field n}
    (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (hm : (∫ x, f x ^ 2 ∂πN n) = 1) :
    (∫⁻ x, ENNReal.ofReal ((f x - 1)^2) ∂πN n) ≤
      2 * ENNReal.ofReal (variance (πN n) f) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let m : ℝ := ∫ x, f x ∂πN n
  have hmean : 0 ≤ m := integral_nonneg hpos
  have hint (g : Field n) (hg : Continuous g) : Integrable g (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hg 1)
  have h1 : Integrable f (πN n) := hint f hf
  have h2 : Integrable (fun x => f x ^ 2) (πN n) :=
    hint _ (hf.pow 2)
  have hex (c : ℝ) :
      (∫ x, (f x - c)^2 ∂πN n) = 1 - 2 * c * m + c^2 := by
    have hsub : Integrable (fun x => f x ^ 2 - 2 * c * f x) (πN n) :=
      h2.sub (h1.const_mul (2 * c))
    calc
      _ = ∫ x, f x ^ 2 - 2 * c * f x + c^2 ∂πN n := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = 1 - 2 * c * m + c^2 := by
        rw [integral_add hsub (integrable_const (c ^ 2)),
          integral_sub h2 (h1.const_mul (2 * c)), integral_const_mul,
          hm, integral_const]
        simp [m]
  have hv : variance (πN n) f = 1 - 2 * m * m + m^2 := hex m
  have hv0 : 0 ≤ variance (πN n) f := by
    unfold variance
    exact integral_nonneg fun x => sq_nonneg _
  have hmle : m ≤ 1 := by
    nlinarith only [hv, hv0, sq_nonneg (m - 1)]
  have hreal :
      (∫ x, (f x - 1)^2 ∂πN n) ≤ 2 * variance (πN n) f := by
    rw [hex 1, hv]
    nlinarith only [mul_nonneg hmean (sub_nonneg.mpr hmle)]
  have hi : Integrable (fun x => (f x - 1)^2) (πN n) :=
    hint _ ((hf.sub continuous_const).pow 2)
  calc
    _ = ENNReal.ofReal (∫ x, (f x - 1)^2 ∂πN n) := by
      exact (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (2 * variance (πN n) f) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

private lemma gap_coefficient (n : ℕ) :
    (ENNReal.ofReal (36 / Count n) +
      ENNReal.ofReal (96 / Count n) * (2 * 576)) *
        ENNReal.ofReal ((Count n - 1) / 4) ≤
      ENNReal.ofReal ((36 + 192 * 576) / 4) := by
  have hp := count_pos n
  have h36 : 0 ≤ 36 / Count n := by positivity
  have h96 : 0 ≤ 96 / Count n := by positivity
  have h96' : 0 ≤ 96 / Count n * (2 * 576) := by positivity
  have hcast : (2 * 576 : ℝ≥0∞) = ENNReal.ofReal (2 * 576) := by
    norm_num
  rw [hcast, ← ENNReal.ofReal_mul h96,
    ← ENNReal.ofReal_add h36 h96',
    ← ENNReal.ofReal_mul (add_nonneg h36 h96')]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  <;> linarith

private lemma gap_combine (n : ℕ) {a r d : ℝ≥0∞}
    (ha : a ≤ 2 * (576 * r))
    (hr : r ≤ ENNReal.ofReal ((Count n - 1) / 4) * d) :
    ENNReal.ofReal (36 / Count n) * r +
      ENNReal.ofReal (96 / Count n) * a ≤
        ENNReal.ofReal ((36 + 192 * 576) / 4) * d := by
  calc
    _ ≤ (ENNReal.ofReal (36 / Count n) +
        ENNReal.ofReal (96 / Count n) * (2 * 576)) * r := by
      rw [add_mul, mul_assoc (ENNReal.ofReal (96 / Count n)),
        mul_assoc (2 : ℝ≥0∞)]
      gcongr
    _ ≤ (ENNReal.ofReal (36 / Count n) +
        ENNReal.ofReal (96 / Count n) * (2 * 576)) *
          (ENNReal.ofReal ((Count n - 1) / 4) * d) := by
      gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      have hcoeff := gap_coefficient n
      gcongr

theorem bad_l2_of_gap (hg : Gap) (hh : Hardy)
    {χ : ℝ → ℝ} (hc : Cutoff (1/100) χ)
    (hcol : ∀ n, ∀ x ∈ shell n, 0 ≤ collinearity x) :
    Collinear := by
  intro n hn F hF
  let f : Field n := fun x => √(F x)
  have hf : ContDiff ℝ ∞ f :=
    hF.1.sqrt (fun x => (hF.2.1 x).ne')
  have hpos : ∀ x, 0 ≤ f x := fun x => Real.sqrt_nonneg (F x)
  have hm : (∫ x, f x ^ 2 ∂πN n) = 1 := by
    have hs : (fun x => f x ^ 2) = F := by
      funext x
      exact Real.sq_sqrt (hF.2.1 x).le
    rw [hs]
    exact hF.2.2.mass
  have hb := hh (1/100) χ hc n (by omega) (fun x => f x - 1)
    (hf.sub contDiff_const)
  rw [gap_reduced_sub_one hf] at hb
  have hs := gap_shifted_integral hf.continuous hpos hm
  have hgap := hg n hn f hf
  have hr : reduced f ≤
      ENNReal.ofReal ((Count n - 1) / 4) * production 0 F :=
    (quadratic_consequences (F := F) hf hf).2
  refine (gap_cutoff_le F hc (hcol n)).trans (hb.trans ?_)
  refine gap_combine n ?_ hr
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal ((f x - 1)^2) ∂πN n) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ 2 * ENNReal.ofReal (variance (πN n) f) := hs
    _ ≤ 2 * (576 * reduced f) := by gcongr

end Landau
