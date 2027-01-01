-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelRawNorm
public import Landau.PeelRawCost
public import Landau.PeelZero
public import Landau.LimitForm

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma normalized_maxwell_bound {C : ℝ} (hc : 0 < C) (hm : MaxwellLSI C)
    (hn : 4 ≤ n) {w : Field n} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ x, 0 ≤ w x)
    (hden : Density (πN n) (squareData w))
    (hfin : FiniteH (πN n) (squareData w))
    {d : ℝ} (hd : 0 ≤ d)
    (hcost : cost 0 (rotation w) = ENNReal.ofReal d) :
    H (πN n) (squareData w) / Count n ≤ C * d := by
  have ha : squareData w ∘ affine (0 : V) 1 = squareData w := by
    funext x
    have hx : affine (0 : V) 1 x = x := by
      funext i
      simp [affine]
    exact congrArg (squareData w) hx
  have hlsi := hm n hn 0 1 zero_lt_one (squareData w)
  rw [ha] at hlsi
  have he := hlsi hden
  rw [entropy, if_pos hfin] at he
  have hroot : (fun x => √(squareData w x)) = w := by
    funext x
    exact Real.sqrt_sq (hw0 x)
  have hg : InGraph (fun x => √(squareData w x)) (rotation w) := by
    rw [hroot]
    exact smooth_in_graph hw
  have hprod : production 0 (squareData w) ≤ cost 0 (rotation w) := by
    exact iInf_le
      (fun g : {G : Flux n // InGraph (fun x => √(squareData w x)) G} =>
        cost 0 g.val) ⟨rotation w, hg⟩
  rw [hcost] at hprod
  have hle : ENNReal.ofReal (h (πN n) (squareData w)) ≤
      ENNReal.ofReal (C * d) := by
    rw [ENNReal.ofReal_mul hc.le]
    exact he.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le hd)).mp hle

theorem raw_maxwell {C : ℝ} (hc : 0 < C) (hm : MaxwellLSI C)
    (hn : 4 ≤ n) (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 ≤ u x) :
    rawH (squareData u) ≤ 2 * C / (Count n - 1) * sqCost u := by
  have hN : 0 < Count n := count_pos n
  have htwo : (2 : ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hN' : 0 < Count n - 1 := by linarith
  let m : ℝ := ∫ y, u y ^ 2 ∂πN n
  have hm0 : 0 ≤ m := integral_nonneg (fun y => sq_nonneg (u y))
  rcases eq_or_lt_of_le hm0 with hz | hmpos
  · rw [rawH_zero hu.continuous hz.symm]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hc.le) hN'.le)
      (sqCost_nonneg u)
  · obtain ⟨hw, hw0, hden, hfin, hraw⟩ :=
      raw_normalized u hu hp (m := m) rfl hmpos
    obtain ⟨hsq, hcost⟩ := sq_cost_factor u hu hmpos
    have hd : 0 ≤ 2 / (Count n * (Count n - 1)) * sqCost u / m := by
      exact div_nonneg
        (mul_nonneg
          (div_nonneg (by norm_num) (mul_nonneg hN.le hN'.le)) hsq)
        hmpos.le
    have hbound := normalized_maxwell_bound hc hm hn hw hw0 hden hfin hd hcost
    rw [hraw]
    refine le_trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hN).mp hbound) hmpos.le) ?_
    apply le_of_eq
    field_simp <;> ring

end Peel

end Landau
