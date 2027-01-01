-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

/-- Superadditivity of the lower limit along the naturals, from tail infima. -/
private lemma tail_add (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + liminf b atTop ≤ liminf (fun k => a k + b k) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
  have mono : ∀ c : ℕ → ℝ≥0∞, Monotone (fun m => ⨅ k, ⨅ (_ : k ≥ m), c k) := by
    intro c m p hmp
    exact le_iInf₂ fun k hk => iInf₂_le k (le_trans hmp hk)
  rw [ENNReal.iSup_add_iSup_of_monotone (mono a) (mono b)]
  refine iSup_mono fun m => ?_
  exact le_iInf₂ fun k hk => add_le_add (iInf₂_le k hk) (iInf₂_le k hk)

/-- Every smooth approximating sequence bounds the relaxed cost. -/
private lemma relaxed_le (q : Field n → ℝ≥0∞) {f : Field n} {u : ℕ → Field n}
    (smooth : ∀ k, ContDiff ℝ ∞ (u k))
    (lim : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0)) :
    relaxedForm q f ≤ liminf (fun k => q (u k)) atTop := by
  unfold relaxedForm
  exact iInf_le (fun w : {w : ℕ → Field n // (∀ k, ContDiff ℝ ∞ (w k)) ∧
      Tendsto (fun k => eLpNorm (w k - f) 2 (πN n)) atTop (𝓝 0)} =>
    liminf (fun k => q (w.val k)) atTop) ⟨u, smooth, lim⟩

private lemma null_of_bound {a b c : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ k, c k ≤ a k + b k) :
    Tendsto c atTop (𝓝 0) := by
  have hab : Tendsto (fun k => a k + b k) atTop (𝓝 0) := by
    simpa using ha.add hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab
    (fun _ => by simp) h

private lemma add_null {f g : Field n} {u v : ℕ → Field n}
    (hu : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0))
    (hv : Tendsto (fun k => eLpNorm (v k - g) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((u k + v k) - (f + g)) 2 (πN n)) atTop (𝓝 0) := by
  refine null_of_bound hu hv fun k => ?_
  have split : (u k + v k) - (f + g) = (u k - f) + (v k - g) :=
    add_sub_add_comm _ _ _ _
  rw [split]
  exact eLpNorm_add_le one_le_two

private lemma sub_null {f g : Field n} {u v : ℕ → Field n}
    (hu : Tendsto (fun k => eLpNorm (u k - f) 2 (πN n)) atTop (𝓝 0))
    (hv : Tendsto (fun k => eLpNorm (v k - g) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((u k - v k) - (f - g)) 2 (πN n)) atTop (𝓝 0) := by
  refine null_of_bound hu hv fun k => ?_
  have split : (u k - v k) - (f - g) = (u k - f) - (v k - g) :=
    sub_sub_sub_comm _ _ _ _
  rw [split]
  exact eLpNorm_sub_le one_le_two

theorem upper (pre : PreEnergy q) (recov : Recovery q) : ParaUpper (relaxedForm q) := by
  intro f g hf hg
  by_cases top_f : relaxedForm q f = ⊤
  · rw [top_f, ENNReal.mul_top two_ne_zero, top_add]
    exact le_top
  by_cases top_g : relaxedForm q g = ⊤
  · rw [top_g, ENNReal.mul_top two_ne_zero, add_top]
    exact le_top
  obtain ⟨u, smooth_u, near_u, cost_u⟩ := recov f hf top_f
  obtain ⟨v, smooth_v, near_v, cost_v⟩ := recov g hg top_g
  have plus : relaxedForm q (f + g) ≤ liminf (fun k => q (u k + v k)) atTop :=
    relaxed_le q (u := fun k => u k + v k)
      (fun k => (smooth_u k).add (smooth_v k)) (add_null near_u near_v)
  have minus : relaxedForm q (f - g) ≤ liminf (fun k => q (u k - v k)) atTop :=
    relaxed_le q (u := fun k => u k - v k)
      (fun k => (smooth_u k).sub (smooth_v k)) (sub_null near_u near_v)
  have total : Tendsto (fun k => q (u k + v k) + q (u k - v k)) atTop
      (𝓝 (2 * relaxedForm q f + 2 * relaxedForm q g)) := by
    have same : (fun k => q (u k + v k) + q (u k - v k)) =
        fun k => 2 * q (u k) + 2 * q (v k) :=
      funext fun k => pre.parallelogram _ _ (smooth_u k) (smooth_v k)
    rw [same]
    exact (ENNReal.Tendsto.const_mul cost_u (Or.inr ENNReal.ofNat_ne_top)).add
      (ENNReal.Tendsto.const_mul cost_v (Or.inr ENNReal.ofNat_ne_top))
  calc relaxedForm q (f + g) + relaxedForm q (f - g)
      ≤ liminf (fun k => q (u k + v k)) atTop +
          liminf (fun k => q (u k - v k)) atTop := add_le_add plus minus
    _ ≤ liminf (fun k => q (u k + v k) + q (u k - v k)) atTop := tail_add _ _
    _ = 2 * relaxedForm q f + 2 * relaxedForm q g := total.liminf_eq

end ClosureForm

end Landau
