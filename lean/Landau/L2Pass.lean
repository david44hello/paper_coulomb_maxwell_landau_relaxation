-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pairQ_same (γ ε : ℝ) (φ : ℝ → ℝ) (v : V) :
    pairQ γ ε φ v v = 0 := by
  have hz : cross v v = 0 := by
    unfold cross
    rw [cross_self] <;> rfl
  simp [pairQ, hz]

private lemma pairQ_continuousAt_zero (γ : ℝ) (φ : ℝ → ℝ)
    (v w : V) (hne : v ≠ w) :
    ContinuousAt (fun ε : ℝ => pairQ γ ε φ v w) 0 := by
  have hp : ContinuousAt
      (fun ε : ℝ => (‖v - w‖ ^ 2 + ε) ^ (γ / 2)) 0 := by
    apply ContinuousAt.rpow_const
    · fun_prop
    · left
      simpa only [add_zero] using
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  unfold pairQ
  exact (continuousAt_const.mul hp).mul continuousAt_const

private lemma continuous_cross_gas {n : ℕ} (i j : Idx n) :
    Continuous (fun x : Gas n => cross (x i) (x j)) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] V :=
    { toFun := WithLp.toLp 2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc (l : Idx n) (a : Fin 3) :
      Continuous (fun x : Gas n => x l a) := by
    exact (EuclideanSpace.proj a).continuous.comp (continuous_apply l)
  have hp (a b : Fin 3) :
      Continuous (fun x : Gas n =>
        x i a * x j b - x i b * x j a) :=
    ((hc i a).mul (hc j b)).sub ((hc i b).mul (hc j a))
  have h : Continuous (fun x : Gas n =>
      (x i).ofLp ⨯₃ (x j).ofLp) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact hp 1 2
    · exact hp 2 0
    · exact hp 0 1
  exact L.continuous_of_finiteDimensional.comp h

private lemma measurable_pairQ_gas {n : ℕ} (γ ε : ℝ) (φ : ℝ → ℝ)
    (hc : ContDiff ℝ 2 φ) (i j : Idx n) :
    Measurable (fun x : Gas n => pairQ γ ε φ (x i) (x j)) := by
  have h₁ : ContDiff ℝ 1 (deriv φ) := by
    apply ContDiff.deriv'
    simpa only [one_add_one_eq_two] using hc
  have h₂ : ContDiff ℝ 0 (deriv (deriv φ)) := by
    apply ContDiff.deriv'
    simpa only [zero_add] using h₁
  have hm₁ : Measurable (deriv φ) := h₁.continuous.measurable
  have hm₂ : Measurable (deriv (deriv φ)) := h₂.continuous.measurable
  have hcross := (continuous_cross_gas i j).measurable
  unfold pairQ
  fun_prop

theorem measurable_drift {n : ℕ} (γ ε : ℝ) (φ : ℝ → ℝ)
    (hc : ContDiff ℝ 2 φ) :
    Measurable (drift (n := n) γ ε φ) := by
  have hp : ∀ i j : Idx n,
      Measurable (fun x : Gas n => pairQ γ ε φ (x i) (x j)) :=
    fun i j => measurable_pairQ_gas γ ε φ hc i j
  unfold drift
  fun_prop

theorem drift_ae_continuousAt_zero {n : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    (diag : ∀ i j : Idx n, i ≠ j → ∀ᵐ x ∂πN n, x i ≠ x j) :
    ∀ᵐ x ∂πN n, ContinuousAt (fun ε : ℝ => drift γ ε φ x) 0 := by
  have hdiag : ∀ᵐ x ∂πN n, ∀ i j : Idx n, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact (diag i j hij).mono fun _ hx _ => hx
  filter_upwards [hdiag] with x hx
  have hp (i j : Idx n) :
      ContinuousAt (fun ε : ℝ => pairQ γ ε φ (x i) (x j)) 0 := by
    by_cases hij : i = j
    · subst j
      simp only [pairQ_same]
      exact continuousAt_const
    · exact pairQ_continuousAt_zero γ φ (x i) (x j) (hx i j hij)
  unfold ContinuousAt
  simp only [drift, div_eq_mul_inv]
  refine Tendsto.mul ?_ tendsto_const_nhds
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (hp i j).tendsto

private lemma memLp_sum_fields {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Field n) (hf : ∀ i, MemLp (f i) 2 (πN n)) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 (πN n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    letI : IsProbabilityMeasure (πN n) := gas_probability n
    simp only [Finset.sum_empty]
    exact memLp_const (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma drift_memLp_bound {n : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    (hd : ∀ i j : Idx n, i ≠ j →
      ∃ M : Field n, MemLp M 2 (πN n) ∧ ∀ᵐ x ∂πN n,
        ∀ ε : ℝ, 0 ≤ ε → |pairQ γ ε φ (x i) (x j)| ≤ M x) :
    ∃ B : Field n, MemLp B 2 (πN n) ∧ ∀ᵐ x ∂πN n,
      ∀ ε : ℝ, 0 ≤ ε → ‖drift γ ε φ x‖ ≤ B x := by
  classical
  have hall : ∀ i j : Idx n,
      ∃ M : Field n, MemLp M 2 (πN n) ∧ ∀ᵐ x ∂πN n,
        ∀ ε : ℝ, 0 ≤ ε → |pairQ γ ε φ (x i) (x j)| ≤ M x := by
    intro i j
    by_cases hij : i = j
    · subst j
      letI : IsProbabilityMeasure (πN n) := gas_probability n
      refine ⟨fun _ => 0, memLp_const (0 : ℝ), ?_⟩
      exact Eventually.of_forall fun x ε _ => by simp [pairQ_same]
    · exact hd i j hij
  choose M hM hbound using hall
  let D : ℝ := 2 * Count n * (Count n - 1)
  let B : Field n := fun x => |D|⁻¹ * (∑ i, ∑ j, M i j x)
  have hsum : MemLp (fun x => ∑ i, ∑ j, M i j x) 2 (πN n) := by
    exact memLp_sum_fields Finset.univ
      (fun i x => ∑ j, M i j x)
      (fun i => memLp_sum_fields Finset.univ (M i) (hM i))
  have hB : MemLp B 2 (πN n) := by
    exact hsum.const_mul (|D|⁻¹)
  refine ⟨B, hB, ?_⟩
  have hcommon : ∀ᵐ x ∂πN n, ∀ i j : Idx n,
      ∀ ε : ℝ, 0 ≤ ε → |pairQ γ ε φ (x i) (x j)| ≤ M i j x := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hbound i j
  filter_upwards [hcommon] with x hx
  intro ε hε
  have hs : |∑ i, ∑ j, pairQ γ ε φ (x i) (x j)| ≤
      ∑ i, ∑ j, M i j x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    exact hx i j ε hε
  rw [Real.norm_eq_abs]
  change |(∑ i, ∑ j, pairQ γ ε φ (x i) (x j)) / D| ≤
    |D|⁻¹ * (∑ i, ∑ j, M i j x)
  rw [abs_div, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private lemma dominated_sequence {n : ℕ} (F : ℕ → Field n) (f B : Field n)
    (hm : ∀ k, AEStronglyMeasurable (F k) (πN n))
    (hB : MemLp B 2 (πN n))
    (hb : ∀ k, ∀ᵐ x ∂πN n, ‖F k x‖ ≤ B x)
    (hl : ∀ᵐ x ∂πN n, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => eLpNorm (F k - f) 2 (πN n)) atTop (𝓝 0) := by
  have hf : AEStronglyMeasurable f (πN n) := by
    first
    | exact aestronglyMeasurable_of_tendsto_ae _ hm hl
    | exact aestronglyMeasurable_of_tendsto_ae hm hl
  have hb' : ∀ᵐ x ∂πN n, ∀ k, ‖F k x‖ ≤ B x :=
    ae_all_iff.mpr hb
  have hbf : ∀ᵐ x ∂πN n, ‖f x‖ ≤ B x := by
    filter_upwards [hl, hb'] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  have hdom : Integrable (fun x => ‖2 * B x‖ ^ 2) (πN n) := by
    have h := hB.const_mul (2 : ℝ)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hmeas (k : ℕ) :
      AEStronglyMeasurable (fun x => ‖F k x - f x‖ ^ 2) (πN n) := by
    simp only [sq]
    exact ((hm k).sub hf).norm.mul ((hm k).sub hf).norm
  have hd (k : ℕ) :
      ∀ᵐ x ∂πN n, ‖‖F k x - f x‖ ^ 2‖ ≤ ‖2 * B x‖ ^ 2 := by
    filter_upwards [hb k, hbf] with x hx hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      ‖F k x - f x‖ ≤ ‖F k x‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ B x + B x := add_le_add hx hy
      _ = 2 * B x := (two_mul _).symm
      _ ≤ ‖2 * B x‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
  have hi (k : ℕ) :
      Integrable (fun x => ‖F k x - f x‖ ^ 2) (πN n) :=
    hdom.mono' (hmeas k) (hd k)
  have ht : Tendsto (fun k => ∫ x, ‖F k x - f x‖ ^ 2 ∂πN n)
      atTop (𝓝 (0 : ℝ)) := by
    have hz : ∀ᵐ x ∂πN n,
        Tendsto (fun k => ‖F k x - f x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hl] with x hx
      have hc : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) :=
        tendsto_const_nhds
      simpa using (hx.sub hc).norm.pow 2
    have ht' : Tendsto (fun k => ∫ x, ‖F k x - f x‖ ^ 2 ∂πN n)
        atTop (𝓝 (∫ _ : Gas n, (0 : ℝ) ∂πN n)) := by
      exact tendsto_integral_of_dominated_convergence
        (fun x => ‖2 * B x‖ ^ 2) hmeas hdom hd hz
    simpa using ht'
  have he (k : ℕ) :
      eLpNorm (F k - f) 2 (πN n) =
        (ENNReal.ofReal (∫ x, ‖F k x - f x‖ ^ 2 ∂πN n)) ^ (1 / (2 : ℝ)) := by
    have hdiff : AEStronglyMeasurable (F k - f) (πN n) :=
      (hm k).sub hf
    have hnn : 0 ≤ᵐ[πN n] (fun x => ‖F k x - f x‖ ^ 2) :=
      Eventually.of_forall fun x => sq_nonneg _
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have heq (y : ℝ) : ENNReal.ofReal ‖y‖ = ‖y‖ₑ := by
      have hfin : (‖y‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      exact ENNReal.ofReal_toReal hfin
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal]
    · rw [ofReal_integral_eq_lintegral_ofReal (hi k) hnn]
      simp only [htwo, one_div]
      congr 1
      apply lintegral_congr
      intro x
      rw [Pi.sub_apply, ENNReal.ofReal_pow (norm_nonneg _), heq]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    all_goals
      first
      | exact hdiff
      | exact hdiff.aemeasurable
      | norm_num
  have hp : Continuous (fun y : ℝ => (ENNReal.ofReal y) ^ (1 / (2 : ℝ))) := by
    exact (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).comp
      ENNReal.continuous_ofReal
  simp_rw [he]
  simpa only [Function.comp_def, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1 / (2 : ℝ))] using
    (hp.tendsto 0).comp ht

theorem dominated_generator {n : ℕ} (γ : ℝ) (φ : ℝ → ℝ)
    (diag : ∀ i j : Idx n, i ≠ j → ∀ᵐ x ∂πN n, x i ≠ x j)
    (hd : ∀ i j : Idx n, i ≠ j →
      ∃ M : Field n, MemLp M 2 (πN n) ∧ ∀ᵐ x ∂πN n,
        ∀ ε : ℝ, 0 ≤ ε → |pairQ γ ε φ (x i) (x j)| ≤ M x)
    (hc : ContDiff ℝ 2 φ) :
    Tendsto (fun ε => eLpNorm (drift (n := n) γ ε φ - drift γ 0 φ) 2 (πN n))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := drift_memLp_bound γ φ hd
  have hcont := drift_ae_continuousAt_zero γ φ diag
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  let v : ℕ → ℝ := fun k => max (u k) 0
  have hvnonneg (k : ℕ) : 0 ≤ v k := le_max_right _ _
  have hev : v =ᶠ[atTop] u := by
    filter_upwards [hu.eventually self_mem_nhdsWithin] with k hk
    exact max_eq_left (le_of_lt hk)
  have hv : Tendsto v atTop (𝓝 (0 : ℝ)) :=
    (hu.mono_right nhdsWithin_le_nhds).congr' hev.symm
  let F : ℕ → Field n := fun k => drift γ (v k) φ
  have hm : ∀ k, AEStronglyMeasurable (F k) (πN n) := by
    intro k
    exact (measurable_drift γ (v k) φ hc).aestronglyMeasurable
  have hbound : ∀ k, ∀ᵐ x ∂πN n, ‖F k x‖ ≤ B x := by
    intro k
    filter_upwards [hb] with x hx
    exact hx (v k) (hvnonneg k)
  have hlim : ∀ᵐ x ∂πN n,
      Tendsto (fun k => F k x) atTop (𝓝 (drift γ 0 φ x)) := by
    filter_upwards [hcont] with x hx
    exact hx.tendsto.comp hv
  have ht := dominated_sequence F (drift γ 0 φ) B hm hB hbound hlim
  refine ht.congr' ?_
  filter_upwards [hev] with k hk
  exact congrArg
    (fun ε : ℝ => eLpNorm (drift (n := n) γ ε φ - drift γ 0 φ) 2 (πN n)) hk

end Landau
