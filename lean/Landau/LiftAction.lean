-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma action_norm_eq {n : ℕ} {f : Field n}
    (hf : Integrable f (πN n)) :
    (∫ x, ‖f x‖ ∂πN n) = (eLpNorm f 1 (πN n)).toReal := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  · exact integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable
  · exact hf.aestronglyMeasurable

private lemma action_map_integrable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f : Field n} (hf : Integrable f (πN n)) :
    Integrable (S t f) (πN n) := by
  exact memLp_one_iff_integrable.mp
    (hs.contraction 1 le_rfl t ht f (memLp_one_iff_integrable.mpr hf)).1

private lemma action_map_sub {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f g : Field n} (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    S t (f - g) =ᵐ[πN n] S t f - S t g := by
  have ha := hs.add t ht f (-g) hf hg.neg
  have hn := hs.scale t ht (-1) g hg
  simp only [neg_one_smul] at hn
  simp only [sub_eq_add_neg]
  filter_upwards [ha, hn] with x hx hy
  simpa only [Pi.add_apply, hy] using hx

private lemma action_map_l1_le {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f g : Field n} (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    (∫ x, ‖(S t f - S t g) x‖ ∂πN n) ≤
      ∫ x, ‖(f - g) x‖ ∂πN n := by
  have hfg : MemLp (f - g) 1 (πN n) :=
    memLp_one_iff_integrable.mpr (hf.sub hg)
  rw [action_norm_eq ((action_map_integrable hs ht hf).sub
        (action_map_integrable hs ht hg)),
      action_norm_eq (hf.sub hg),
      ← eLpNorm_congr_ae (action_map_sub hs ht hf hg)]
  exact ENNReal.toReal_mono hfg.eLpNorm_lt_top.ne
    (hs.contraction 1 le_rfl t ht (f - g) hfg).2

private lemma action_test_bound {n : ℕ} {v : Field n}
    (hv : MemLp v ⊤ (πN n)) :
    ∃ B : ℝ, ∀ᵐ x ∂πN n, ‖v x‖ ≤ B := by
  refine ⟨(eLpNorm v ⊤ (πN n)).toReal, ?_⟩
  have hess : ∀ᵐ x ∂πN n, ‖v x‖ₑ ≤ eLpNorm v ⊤ (πN n) := by
    rw [eLpNorm_exponent_top] <;> first
      | exact enorm_ae_le_eLpNormEssSup v (πN n)
      | exact hv.aestronglyMeasurable
  filter_upwards [hess] with x hx
  simpa using ENNReal.toReal_mono hv.eLpNorm_lt_top.ne hx

private lemma action_pairing_limit {n : ℕ} {v : Field n} {B : ℝ}
    (hv : AEStronglyMeasurable v (πN n))
    (hB : ∀ᵐ x ∂πN n, ‖v x‖ ≤ B)
    {U : ℕ → Field n} {u : Field n}
    (hU : ∀ k, Integrable (U k) (πN n))
    (hu : Integrable u (πN n))
    (hd : Tendsto (fun k => ∫ x, ‖(U k - u) x‖ ∂πN n) atTop (𝓝 0)) :
    Tendsto (fun k => pairing (U k) v) atTop (𝓝 (pairing u v)) := by
  have hi (f : Field n) (hf : Integrable f (πN n)) :
      Integrable (fun x => f x * v x) (πN n) := by
    refine (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul hv) ?_
    filter_upwards [hB] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hlim : Tendsto
      (fun k => (∫ x, ‖(U k - u) x‖ ∂πN n) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hd.mul_const B
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  unfold pairing
  rw [← integral_sub (hi (U k) (hU k)) (hi u hu), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae ((hi (U k) (hU k)).sub (hi u hu)).norm
    (((hU k).sub hu).norm.mul_const B) ?_
  filter_upwards [hB] with x hx
  change ‖U k x * v x - u x * v x‖ ≤ ‖U k x - u x‖ * B
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

private lemma action_truncations {n : ℕ} (u : Field n)
    (hu : Integrable u (πN n)) (hp : (0 : Field n) ≤ᵐ[πN n] u) :
    ∃ U : ℕ → Field n, (∀ k, MemLp (U k) 2 (πN n)) ∧
      (∀ k, (0 : Field n) ≤ᵐ[πN n] U k) ∧
      (∀ k, Integrable (U k) (πN n)) ∧
      Tendsto (fun k => ∫ x, ‖(U k - u) x‖ ∂πN n) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let U : ℕ → Field n := fun k x => min (max (u x) 0) (k : ℝ)
  have hpos (k : ℕ) (x : Gas n) : 0 ≤ U k x :=
    le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have hm (k : ℕ) : AEStronglyMeasurable (U k) (πN n) := by
    have hc : Continuous (fun y : ℝ => min (max y 0) (k : ℝ)) := by
      fun_prop
    exact (hc.measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  have hU2 (k : ℕ) : MemLp (U k) 2 (πN n) := by
    refine MemLp.of_bound (hm k) (k : ℝ) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos k x)]
    exact min_le_right _ _
  have hU1 (k : ℕ) : Integrable (U k) (πN n) :=
    (hU2 k).integrable (by norm_num)
  refine ⟨U, hU2, fun k => ae_of_all _ (hpos k), hU1, ?_⟩
  have hlim : Tendsto (fun k => ∫ x, ‖(U k - u) x‖ ∂πN n) atTop
      (𝓝 (∫ _ : Gas n, (0 : ℝ) ∂πN n)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun k => ((hU1 k).sub hu).norm.aestronglyMeasurable) hu.norm ?_ ?_
    · intro k
      filter_upwards [hp] with x hx
      change 0 ≤ u x at hx
      have hle : U k x ≤ u x := by
        change min (max (u x) 0) (k : ℝ) ≤ u x
        rw [max_eq_left hx]
        exact min_le_left _ _
      change ‖‖U k x - u x‖‖ ≤ ‖u x‖
      rw [norm_norm, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle),
        Real.norm_eq_abs, abs_of_nonneg hx]
      linarith [hpos k x]
    · filter_upwards [hp] with x hx
      change 0 ≤ u x at hx
      obtain ⟨N, hN⟩ := exists_nat_gt (u x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : u x ≤ (k : ℝ) := hN.le.trans (by exact_mod_cast hk)
      change (0 : ℝ) = ‖U k x - u x‖
      simp [U, max_eq_left hx, min_eq_left hk']
  simpa using hlim

theorem extend_action {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞} {b c : ℝ} (hs : Generated Q S)
    {v : Field n} (hv : MemLp v ⊤ (πN n))
    (h : ∀ u : Field n, MemLp u 2 (πN n) → (0 : Field n) ≤ᵐ[πN n] u → TestEstimate S u v b c)
    (u : Field n) (hu : Integrable u (πN n)) (hp : (0 : Field n) ≤ᵐ[πN n] u) :
    TestEstimate S u v b c := by
  obtain ⟨U, hU2, hUpos, hU1, hlim⟩ := action_truncations u hu hp
  obtain ⟨B, hB⟩ := action_test_bound hv
  have hpair := action_pairing_limit hv.aestronglyMeasurable hB hU1 hu hlim
  have hmass : Tendsto (fun k => ∫ x, U k x ∂πN n) atTop
      (𝓝 (∫ x, u x ∂πN n)) := by
    have hone : ∀ᵐ x ∂πN n, ‖(fun _ : Gas n => (1 : ℝ)) x‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun _ => by simp
    simpa only [pairing, mul_one] using
      action_pairing_limit (v := fun _ => 1) (B := 1)
        aestronglyMeasurable_const hone hU1 hu hlim
  intro t ht
  have hS1 (k : ℕ) : Integrable (S t (U k)) (πN n) :=
    action_map_integrable hs ht (hU1 k)
  have hSu : Integrable (S t u) (πN n) :=
    action_map_integrable hs ht hu
  have hSlim : Tendsto
      (fun k => ∫ x, ‖(S t (U k) - S t u) x‖ ∂πN n) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun x => norm_nonneg _) ?_ hlim
    intro k
    exact action_map_l1_le hs ht (hU1 k) hu
  have hSpair := action_pairing_limit hv.aestronglyMeasurable hB hS1 hSu hSlim
  exact le_of_tendsto_of_tendsto hSpair
    (hpair.add (hmass.const_mul (actionBound b c t)))
    (Eventually.of_forall fun k => h (U k) (hU2 k) (hUpos k) t ht)

end Landau
