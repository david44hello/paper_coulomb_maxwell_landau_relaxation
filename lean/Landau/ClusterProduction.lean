-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterOutsideCharge
public import Landau.ClusterChargeScale
public import Landau.ClusterSizeCount
public import Landau.ClusterRateIntegral
public import Landau.ClusterRateToCost
public import Landau.ClusterCandidateCost
public import Landau.ClusterSoftCharge

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private theorem rate_tiers (h : Regime R δ a) (hf : Profile R δ a f)
    (ha : 0 < α) (he : 0 < ε) {U W D : ℝ} (hU : 0 < U) (hW : 0 < W)
    (hD : D = 4 * (3*(32/a)^2) * (U+W))
    (hz : 0 < normMass (packet A f))
    (hi : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      (∫ x, residue A f i x * onSlab R δ a (x i) * singular α ε (x i) (x j) ∂πN n)
        ≤ U*δ^(-α)*normMass (packet A f))
    (ho : ∀ i ∈ A, ∀ j ∉ A,
      (∫ x, residue A f i x * onSlab R δ a (x i) * singular α ε (x i) (x j) ∂πN n)
        ≤ W*normMass (packet A f)) :
    (∑ i, ∑ j, ∫ x, softCoeff (-2-α) ε i j x *
      ‖rotation (packet A f) i j x‖^2 ∂πN n) ≤
      (A.card : ℝ)^2 * (D * normMass (packet A f) * (δ^(-α)/δ^2)) +
      2 * A.card * Count n * (D * normMass (packet A f) * (δ^2)⁻¹) := by
  have hδ := h.thin
  have ha0 := h.bounds.2.1
  have hd : 0 < D := by rw [hD]; positivity
  have h1 : 0 ≤ D * normMass (packet A f) * (δ^(-α)/δ^2) := by positivity
  have h2 : 0 ≤ D * normMass (packet A f) * (δ^2)⁻¹ := by positivity
  have ht := angular_scale_cost hδ ha0 hz hU hW hD α
  have hmul : 0 ≤ 2 * (3*(32/(a*δ))^2) := by positivity
  refine sum_tiers h1 h2 (fun i j => ∫ x, softCoeff (-2-α) ε i j x *
    ‖rotation (packet A f) i j x‖^2 ∂πN n) A ?_ ?_ ?_ ?_
  · intro i hI j hJ
    by_cases hij : i = j
    · subst j
      have h0 : cross 0 (0:V) = 0 := by unfold cross; rw [cross_self]; rfl
      simp only [rotation,sub_self,h0,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,integral_zero]
      exact h1
    have hb := regular_rate_bound (A := A) h hf ha he i j
    rw [ite_eq_left hI, ite_eq_left hJ] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hi i hI j hJ hij) (hi j hJ i hI (Ne.symm hij))) hmul).trans ht.1)
  · intro i hI j hJ
    have hb := regular_rate_bound (A := A) h hf ha he i j
    rw [ite_eq_left hI, ite_eq_right hJ, add_zero] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (ho i hI j hJ) hmul).trans ht.2)
  · intro i hI j hJ
    have hb := regular_rate_bound (A := A) h hf ha he i j
    rw [ite_eq_right hI, ite_eq_left hJ, zero_add] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (ho j hJ i hI) hmul).trans ht.2)
  · intro i hI j hJ
    simpa only [ite_eq_right hI, ite_eq_right hJ, zero_add, mul_zero] using
      regular_rate_bound (A := A) h hf ha he i j

theorem production_uniform (proj : ProjectionLaw) (ha0 : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ α k : ℝ, 0 < α → α ≤ 1 → kStar α < k → ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
      {ν : Measure (Data A)} {R : ℝ} {f : V → ℝ},
      Polar r ν → Regime R (thickness α k R) a → Group R A →
      Profile R (thickness α k R) a f →
      0 < admixture k R → admixture k R < 1 → 0 < normMass (packet A f) →
      production (-2-α) (candidate A f (admixture k R)) ≤ ENNReal.ofReal C := by
  obtain ⟨W,hW,hout⟩ := outside_charge proj ha0
  obtain ⟨B,hB,hball⟩ := ball_singular
  let U := exp 100 * B * 125 / a
  let D := 4 * (3*(32/a)^2) * (U+W)
  have hU : 0 < U := by unfold U; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro α k ha ha' hk n m A r ν R f hp h hA hf hp0 hp1 hz
  apply candidate_cost h hf hA ha ha' hk hp0 hp1 hz hD
  apply cost_from_pairs (by linarith) (packet_smooth hf.smooth A)
  intro ε he
  have hN : 1 < Count n := by unfold Count; norm_cast; omega
  have hmul : 0 ≤ 2 / (Count n * (Count n-1)) :=
    div_nonneg (by norm_num) (mul_nonneg (zero_lt_one.trans hN).le (sub_nonneg.mpr hN.le))
  apply mul_le_mul_of_nonneg_left _ hmul
  refine rate_tiers h hf ha he hU hW rfl hz ?_ (hout hp h hA hf ha ha' he)
  intro i hi j hj hij
  have hd := h.thin
  exact inner_singular_bound hp h hA hf ⟨i,hi⟩ ⟨j,hj⟩
    (fun e => hij (congrArg Subtype.val e)) ha ha' he hB
    (fun z => hball α ha ha' ε he z _ (by positivity))

end Cluster

end Landau
