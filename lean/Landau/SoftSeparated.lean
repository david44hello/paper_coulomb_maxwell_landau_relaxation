-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftMiddle
public import Landau.SoftTotalMoment
public import Landau.SoftGeometry
public import Landau.SoftDistant
public import Landau.SoftCoercive
public import Landau.SoftRetain
public import Landau.PovznerBridge

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

lemma separated_symm (γ ε : ℝ) (φ : ℝ → ℝ) (v w : V) :
    separatedQ γ ε φ v w = separatedQ γ ε φ w v := by
  unfold separatedQ size
  rw [norm_sub_rev v w, add_comm (weight v), q_symm γ ε φ v w]

theorem separated_total (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ n, 2 ≤ n → ∀ x ∈ shell n, totalQ (separatedQ (-2-α) ε φ) x ≤
      A - c * levelMoment (ratePower k α) x := by
  obtain ⟨C,hC,up⟩ := separated_upper ha ha' hk
  obtain ⟨K,c,hK,hc,neg⟩ := separated_negative ha ha' hk
  let s := ratePower k α
  have hs : 0 < s := by unfold s ratePower; linarith
  obtain ⟨B,hB,env⟩ := drift_envelope hs (show 13 ≤ K by linarith) hc hC
  obtain ⟨A,hA,sum⟩ := retain_negative hs hc hB
  refine ⟨A,c/4,hA,by positivity,?_⟩
  intro φ hφ ε he n hn x hx
  have ordered (v w : V) (hv : ‖w‖ ≤ ‖v‖) :
      separatedQ (-2-α) ε φ v w ≤ B*weight v^(s/2)*weight w^(s/2) -
        c*(weight v^s*(1-‖w‖^2/12)+weight w^s*(1-‖v‖^2/12)) :=
    env _ _ _ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (up φ hφ ε he.1 v w hv) (neg φ hφ ε he v w)
  apply sum n hn x hx
  intro i j
  rcases le_total ‖x j‖ ‖x i‖ with h|h
  · exact ordered _ _ h
  · rw [separated_symm]
    exact (ordered _ _ h).trans (le_of_eq (by ring))

theorem size_to_pair {s : ℝ} (hs : 0 ≤ s)
    (v w : V) (h : ‖v-w‖^2 < size v w / 16) :
    size v w ^ (s+1) ≤ 4^(s+1) * weight v^s * weight w := by
  have hx : 0 < weight v := by unfold weight; positivity
  have hS : 0 < size v w := by unfold size weight; positivity
  obtain ⟨hv,hw⟩ := near_sizes v w h
  rw [Real.rpow_add hS,Real.rpow_one,Real.rpow_add (by norm_num : (0:ℝ)<4),Real.rpow_one]
  have ht := Real.rpow_le_rpow hS.le hv hs
  rw [Real.mul_rpow (by norm_num) hx.le] at ht
  exact (mul_le_mul ht hw hS.le (by positivity)).trans_eq (by ring)

theorem middle_total (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) (hs : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, testPower k φ → ∀ ε : ℝ, 0 < ε →
      ∀ Λ : ℝ, 0 < Λ → ∀ n, ∀ x ∈ shell n,
      totalQ (farQ (-2-α) ε σ Λ φ) x ≤ totalQ (separatedQ (-2-α) ε φ) x +
        C * Λ^(-α) * levelMoment (midPower k α σ) x := by
  obtain ⟨C,hC,up⟩ := middle_upper ha ha' hk hs
  let q := midPower k α σ
  have hq : 0 ≤ q := by unfold q midPower; nlinarith
  refine ⟨4*C*4^(q+1),by positivity,?_⟩
  intro φ hφ ε he Λ hΛ n x hx
  let g := farQ (-2-α) ε σ Λ φ
  let f := separatedQ (-2-α) ε φ
  have h := weighted_total (s := q) (by positivity : 0 ≤ C*Λ^(-α)*4^(q+1))
    x hx (fun v w => g v w - f v w) (by
      intro v w
      have hn : 0 ≤ C * Λ^(-α) * 4^(q+1) * weight v^q * weight w := by
        unfold weight; positivity
      by_cases ht : ‖v-w‖^2 < size v w / 16
      · simp only [g,f,farQ,separatedQ,near,ht,true_and,ite_true,sub_zero]
        split
        · exact hn
        next hdist =>
          exact (up φ hφ ε he Λ hΛ v w (le_of_not_gt hdist)).trans
            ((mul_le_mul_of_nonneg_left (size_to_pair hq v w ht)
              (by positivity : 0 ≤ C * Λ^(-α))).trans_eq (by ring))
      simp only [g,f,farQ,separatedQ,near,ht,false_and,ite_false,sub_self]
      exact hn)
  have heq : totalQ (fun v w => g v w - f v w) x = totalQ g x - totalQ f x := by
    simp only [totalQ,Finset.sum_sub_distrib,sub_div]
  rw [heq] at h
  change totalQ g x ≤ totalQ f x + 4*C*4^(q+1)*Λ^(-α)*levelMoment q x
  linarith only [h]

end Soft

end Landau
