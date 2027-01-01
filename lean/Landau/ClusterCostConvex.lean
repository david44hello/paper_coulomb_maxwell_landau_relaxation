-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterCostMix
public import Landau.ClusterPermRotation
public import Landau.ClusterMixBasic
public import Landau.LimitForm

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private def cc_reindex (e : Equiv.Perm (Idx n)) : Gas n →L[ℝ] Gas n where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_pi
    intro i
    exact continuous_apply (e i)

private lemma cc_permute_smooth (hu : ContDiff ℝ ∞ u)
    (e : Equiv.Perm (Idx n)) :
    ContDiff ℝ ∞ (fun x : Gas n => u (x ∘ e)) := by
  exact hu.comp (cc_reindex e).contDiff

private lemma cc_weight_measurable (γ : ℝ) (i j : Idx n) :
    Measurable (fun x : Gas n => pairWeight γ (x i - x j)) := by
  unfold pairWeight
  have hr : Continuous (fun t : ℝ≥0∞ => t ^ (γ / 2)) := by
    first
    | apply ENNReal.continuous_rpow_const
    | fun_prop
  have hb : Continuous (fun x : Gas n => ‖x i - x j‖ ^ 2) := by
    fun_prop
  exact hr.measurable.comp hb.measurable.ennreal_ofReal

private lemma cc_integral_bound {ι : Type*} [Fintype ι]
    (w : Gas n → ℝ≥0∞) (hw : Measurable w)
    (v : Gas n → V) (g : ι → Gas n → V)
    (hg : ∀ e, Continuous (g e))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖v x‖ ^ 2 ≤ c * ∑ e, ‖g e x‖ ^ 2) :
    (∫⁻ x, w x * ENNReal.ofReal (‖v x‖ ^ 2) ∂πN n) ≤
      ENNReal.ofReal c *
        ∑ e, ∫⁻ x, w x * ENNReal.ofReal (‖g e x‖ ^ 2) ∂πN n := by
  let F : ι → Gas n → ℝ≥0∞ :=
    fun e x => w x * ENNReal.ofReal (‖g e x‖ ^ 2)
  have hF : ∀ e, Measurable (F e) := by
    intro e
    have he := hg e
    have hs : Continuous (fun x => ‖g e x‖ ^ 2) := by
      fun_prop
    exact hw.mul hs.measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ∑ e, ENNReal.ofReal c * F e x ∂πN n := by
      apply lintegral_mono
      intro x
      have hnn : ∀ e ∈ (Finset.univ : Finset ι), 0 ≤ ‖g e x‖ ^ 2 :=
        fun _ _ => sq_nonneg _
      calc
        w x * ENNReal.ofReal (‖v x‖ ^ 2) ≤
            w x * ENNReal.ofReal (c * ∑ e, ‖g e x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (h x)) bot_le
        _ = ∑ e, ENNReal.ofReal c * F e x := by
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg hnn,
            mul_left_comm]
          simp only [F, Finset.mul_sum]
    _ = ∑ e, ∫⁻ x, ENNReal.ofReal c * F e x ∂πN n := by
      apply lintegral_finsetSum
      intro e _
      exact measurable_const.mul (hF e)
    _ = ENNReal.ofReal c *
        ∑ e, ∫⁻ x, w x * ENNReal.ofReal (‖g e x‖ ^ 2) ∂πN n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro e _
      exact lintegral_const_mul _ (hF e)

private lemma cc_ordered_sum {ι : Type*} [Fintype ι]
    (a b : ℝ≥0∞) (f : Idx n → Idx n → ℝ≥0∞)
    (g : ι → Idx n → Idx n → ℝ≥0∞)
    (h : ∀ i j, f i j ≤ b * ∑ e, g e i j) :
    a * (∑ i, ∑ j, f i j) ≤
      b * ∑ e, a * (∑ i, ∑ j, g e i j) := by
  have hswap :
      (∑ e, ∑ i, ∑ j, g e i j) = ∑ i, ∑ j, ∑ e, g e i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact Finset.sum_comm
  calc
    _ ≤ a * (∑ i, ∑ j, b * ∑ e, g e i j) := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine Finset.sum_le_sum ?_
      intro i _
      refine Finset.sum_le_sum ?_
      intro j _
      exact h i j
    _ = b * ∑ e, a * (∑ i, ∑ j, g e i j) := by
      simp only [← Finset.mul_sum]
      rw [hswap, mul_left_comm a b]

private lemma cc_cost_bound {ι : Type*} [Fintype ι]
    (γ : ℝ) (v : Flux n) (g : ι → Flux n)
    (hg : ∀ e i j, Continuous (g e i j))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (x : Gas n) (i j : Idx n),
      ‖v i j x‖ ^ 2 ≤ c * ∑ e, ‖g e i j x‖ ^ 2) :
    cost γ v ≤ ENNReal.ofReal c * ∑ e, cost γ (g e) := by
  let P (G : Flux n) (i j : Idx n) : ℝ≥0∞ :=
    ∫⁻ x, pairWeight γ (x i - x j) *
      ENNReal.ofReal (‖G i j x‖ ^ 2) ∂πN n
  refine cc_ordered_sum
    (ENNReal.ofReal (2 / (Count n * (Count n - 1))))
    (ENNReal.ofReal c) (P v) (fun e => P (g e)) ?_
  intro i j
  exact cc_integral_bound
    (fun x : Gas n => pairWeight γ (x i - x j))
    (cc_weight_measurable γ i j) (v i j) (fun e => g e i j)
    (fun e => hg e i j) hc (fun x => h x i j)

private lemma cc_cancel_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp : 0 < p) (d : ℝ≥0∞) :
    ENNReal.ofReal (p / Fintype.card ι) * (∑ _e : ι, d) =
      ENNReal.ofReal p * d := by
  have hnat : 0 < Fintype.card ι := Fintype.card_pos
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast hnat
  have hcast : (Fintype.card ι : ℝ≥0∞) =
      ENNReal.ofReal (Fintype.card ι : ℝ) := by
    simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [hcast, ← ENNReal.ofReal_mul (div_nonneg hp.le hcard.le),
    div_mul_cancel₀ _ hcard.ne']

theorem mix_cost (hu : ContDiff ℝ ∞ u) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (γ : ℝ) :
    production γ (mix u p) ≤ ENNReal.ofReal p * cost γ (rotation u) := by
  obtain ⟨hs, hpos, _⟩ := mix_regular hu hp hp'
  have hroot : ContDiff ℝ ∞ (fun x => √(mix u p x)) :=
    hs.sqrt (fun x => (hpos x).ne')
  have hc : 0 ≤ p / (Fintype.card (Equiv.Perm (Idx n)) : ℝ) :=
    div_nonneg hp.le (Nat.cast_nonneg _)
  calc
    production γ (mix u p) ≤
        cost γ (rotation (fun x => √(mix u p x))) := by
      unfold production
      exact iInf_le
        (fun g : {G : Flux n // InGraph (fun x => √(mix u p x)) G} =>
          cost γ g.val)
        ⟨_, smooth_in_graph hroot⟩
    _ ≤ ENNReal.ofReal (p / Fintype.card (Equiv.Perm (Idx n))) *
        ∑ e : Equiv.Perm (Idx n),
          cost γ (rotation (fun y => u (y ∘ e))) := by
      exact cc_cost_bound γ (rotation (fun x => √(mix u p x)))
        (fun e : Equiv.Perm (Idx n) => rotation (fun y => u (y ∘ e)))
        (fun e i j => rotation_cont (cc_permute_smooth hu e) i j)
        hc (fun x i j => rotation_average_point hu hp hp' x i j)
    _ = ENNReal.ofReal p * cost γ (rotation u) := by
      simp only [permuted_cost _ hu γ]
      exact cc_cancel_card (ι := Equiv.Perm (Idx n)) hp (cost γ (rotation u))

end Cluster

end Landau
