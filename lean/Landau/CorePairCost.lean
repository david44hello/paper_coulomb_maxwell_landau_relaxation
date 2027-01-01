-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CoreSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma tripleD_norm_sq (Y : Directions n) (f : Field n)
    (i j : Idx n) (x : Gas n) :
    ‖tripleD Y f i j x‖ ^ 2 =
      ∑ k, along (Y i j k) f x * along (Y i j k) f x := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  change inner ℝ (along (Y i j k) f x) (along (Y i j k) f x) =
    along (Y i j k) f x * along (Y i j k) f x
  rw [Real.inner_apply]

private lemma pair_along_continuous {Y : Directions n} {w : Coeffs n}
    (hd : SquareData Y w) {f : Field n} (hf : ContDiff ℝ 1 f)
    (i j : Idx n) (k : Fin 3) :
    Continuous (along (Y i j k) f) := by
  unfold along
  exact (hf.continuous_fderiv (by simp)).clm_apply (hd.smooth i j k).continuous

private lemma pair_interaction_integrable {Y : Directions n} {w : Coeffs n}
    (hd : SquareData Y w) {f : Field n} (hf : ContDiff ℝ 1 f)
    (i j : Idx n) (k : Fin 3) :
    Integrable (fun x => w i j x * along (Y i j k) f x *
      along (Y i j k) f x) (πN n) := by
  have ha := pair_along_continuous hd hf i j k
  have hc : Continuous (fun x => w i j x * along (Y i j k) f x *
      along (Y i j k) f x) :=
    ((hd.weight i j).1.continuous.mul ha).mul ha
  exact memLp_one_iff_integrable.mp (shell_bounded hc 1)

private lemma interaction_cost_pair {Y : Directions n} {w : Coeffs n}
    (hd : SquareData Y w) {f : Field n} (hf : ContDiff ℝ 1 f)
    (i j : Idx n) :
    (∫⁻ x, ENNReal.ofReal (w i j x) *
      ENNReal.ofReal (‖tripleD Y f i j x‖ ^ 2) ∂πN n).toReal =
      (∑ k, ∫ x, w i j x * along (Y i j k) f x *
        along (Y i j k) f x ∂πN n) ∧
    (∫⁻ x, ENNReal.ofReal (w i j x) *
      ENNReal.ofReal (‖tripleD Y f i j x‖ ^ 2) ∂πN n) ≠ ⊤ := by
  let g : Fin 3 → Field n := fun k x =>
    w i j x * along (Y i j k) f x * along (Y i j k) f x
  have hi (k : Fin 3) : Integrable (g k) (πN n) :=
    pair_interaction_integrable hd hf i j k
  have hpoint (x : Gas n) :
      w i j x * ‖tripleD Y f i j x‖ ^ 2 = ∑ k, g k x := by
    rw [tripleD_norm_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [g]
    rw [mul_assoc]
  have hnn (x : Gas n) : 0 ≤ ∑ k, g k x := by
    rw [← hpoint x]
    exact mul_nonneg ((hd.weight i j).2 x).le (sq_nonneg _)
  have hs : Integrable (fun x => ∑ k, g k x) (πN n) := by
    apply integrable_finsetSum
    intro k _
    exact hi k
  have heq :
      (∫⁻ x, ENNReal.ofReal (w i j x) *
        ENNReal.ofReal (‖tripleD Y f i j x‖ ^ 2) ∂πN n) =
      ENNReal.ofReal (∫ x, ∑ k, g k x ∂πN n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall hnn)]
    apply lintegral_congr_ae
    filter_upwards with x
    rw [← hpoint x, ENNReal.ofReal_mul ((hd.weight i j).2 x).le]
  rw [heq]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn)]
  change (∫ x, ∑ k, g k x ∂πN n) = ∑ k, ∫ x, g k x ∂πN n
  apply integral_finsetSum
  intro k _
  exact hi k

private lemma interaction_cost_sum {ι : Type} [Fintype ι]
    (a : ι → ℝ≥0∞) (b : ι → ℝ)
    (h : ∀ i, (a i).toReal = b i ∧ a i ≠ ⊤) :
    (∑ i, a i).toReal = (∑ i, b i) ∧ (∑ i, a i) ≠ ⊤ := by
  have hfin : ∀ i ∈ (Finset.univ : Finset ι), a i ≠ ⊤ :=
    fun i _ => (h i).2
  constructor
  · rw [ENNReal.toReal_sum hfin]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  · exact ENNReal.sum_ne_top.mpr hfin

theorem interaction_cost {Y : Directions n} {w : Coeffs n} (hd : SquareData Y w)
    {f : Field n} (hf : ContDiff ℝ 1 f) :
    (squareCost w (tripleD Y f)).toReal = interaction Y w f f ∧
    squareCost w (tripleD Y f) ≠ ⊤ := by
  unfold squareCost interaction
  apply interaction_cost_sum
  intro i
  apply interaction_cost_sum
  intro j
  exact interaction_cost_pair hd hf i j

end ClosureForm

end Landau
