-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FirstScale
public import Landau.SphereInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem eta_cont {Ω : Type} [TopologicalSpace Ω] {F : Ω → ℝ} {s : Set Ω}
    (hf : ContinuousOn F s) (hp : ∀ x, 0 < F x) :
    ContinuousOn (fun x => eta (F x)) s :=
  ((hf.mul (hf.log fun x _ => (hp x).ne')).sub hf).add continuousOn_const

theorem first_small (sob : RowSobolev) (hs : RowSupport) (hn : 4 ≤ n)
    {g : Row n → ℝ} (hg : RowSmooth [] g) (hp : ∀ x, 0 < g x)
    {q D u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hm : (∫ x, g x ∂rowLaw []) = q) (hD : 0 ≤ D)
    (hB : oneRow (fun x => rowSlope [] x (fun y => √(g y))) ≤ ENNReal.ofReal D) :
    oneRow (fun x => particleAtom (Count n) (g x)) ≤
      particleAtom (Count n) q +
        ENNReal.ofReal (8/(Count n*((n:ℝ)-2))*u) * ENNReal.ofReal D +
        ENNReal.ofReal (28/u) * ENNReal.ofReal (∫ x, distanceSquare g x ∂rowLaw []) := by
  have := row_probability ([] : List (Row n))
  have hd : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd2 : 0 < (n:ℝ) - 2 := by linarith
  have hd0 : 0 < (n:ℝ) := by linarith
  have hm0 := count_pos n
  have hm1 : (n:ℝ) ≤ Count n := by simp [Count]
  have hc := hg.2.continuousOn
  have hi := row_of_smooth hs hn .nil hc
  have hq : 0 < q := (positive_integral hi hp).trans_eq hm
  let ρ := fun x => g x / q
  have hρ : Density (rowLaw []) ρ := by
    refine ⟨hg.1.div_const _,Eventually.of_forall fun x => div_nonneg (hp x).le hq.le,?_⟩
    unfold ρ
    rw [integral_div,hm,div_self hq.ne']
  have hρp (x) : 0 < ρ x := div_pos (hp x) hq
  have hρc : ContinuousOn ρ (rowSphere []) := hc.div_const _
  have hρd : ContinuousOn (distanceSquare ρ) (rowSphere []) :=
    (hρc.sqrt.sub continuousOn_const).pow 2
  have hid := row_of_smooth hs hn .nil hρd
  have hie := row_of_smooth hs hn .nil (eta_cont hρc hρp)
  have hiD := row_of_smooth hs hn .nil
    (show ContinuousOn (distanceSquare g) (rowSphere []) from (hc.sqrt.sub continuousOn_const).pow 2)
  have hj := conditional_distance_integral hi hiD hp hm hq hid
  have hiP := row_of_smooth hs hn .nil
    (hρd.rpow_const (p := (n:ℝ)/((n:ℝ)-2)) (fun _ _ => Or.inr (by positivity)))
  have h := small_entropy hρ hd (by positivity : 0 ≤ 4/((n:ℝ)*((n:ℝ)-2))/q * D)
    hu hu' hid hie hiP (sob n hn g hg hp q D hq hD hB)
  have ha : 0 ≤ ∫ x, distanceSquare ρ x ∂rowLaw [] := integral_nonneg fun _ => sq_nonneg _
  have hb := normalized_scale hd hm1 hu hq ha hj h
  have hdist : 0 ≤ ∫ x, distanceSquare g x ∂rowLaw [] := integral_nonneg fun _ => sq_nonneg _
  have heta := eta_nonnegative hq.le
  have hint := (row_of_smooth hs hn .nil (eta_cont hc hp)).div_const (Count n)
  have hpos : ∀ᵐ x ∂rowLaw [], 0 ≤ eta (g x) / Count n :=
    Eventually.of_forall fun x => div_nonneg (eta_nonnegative (hp x).le) hm0.le
  unfold oneRow particleAtom
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos,integral_div,eta_average hi hp hm hq hie,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_div,add_assoc]
  exact add_le_add le_rfl hb

end Landau
