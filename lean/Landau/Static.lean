-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StaticPower
public import Landau.ExpCut
public import Landau.ExpBad

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem master_exponential {γ C : ℝ} (hc : 0 < C) (hm : Master γ C)
    {n : ℕ} (hn : 4 ≤ n) {F : Field n} (hg : Good F) {d : ℝ} (hd : atCost γ F d)
    {β a L : ℝ} (hb : 0 < β) (ha : 0 < a) (hl : 48 ≤ L) :
    h (πN n) F ≤ (C+2) * L ^ (|γ|/2) * d +
      (C+2) * tailFactor β a * exp (-(a/2)*(L/7)^(β/2)) * totalExp F β a := by
  have hL : 0 < L := by linarith
  have hbase := master_real hc hm hn hg hd hl
  have hbad := bad_exp hg hb ha hl
  have ht := exponential_tail hg.1 hb ha hL
  have hfac : 0 < tailFactor β a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have := gas_probability n
  have hnH : 0 ≤ h (πN n) F := div_nonneg (H_nonneg hg.1) (count_pos n).le
  have hge : expMoment F β a ≤ totalExp F β a :=
    le_add_of_nonneg_left (hnH.trans (exp_lower hg hb ha).2)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hge (by positivity))
  have hd' := mul_nonneg (Real.rpow_nonneg hL.le (|γ|/2)) hd.1
  linarith only [hbase, hbad, mul_le_mul_of_nonneg_left ht' hc.le, hd']

/-- Theorem 3.3 from Proposition 3.2. The two constants common to the
power and exponential cases are chosen before the moment parameters. -/
theorem static_of_master {γ C : ℝ} (hc : 0 < C) (hm : Master γ C) :
    StaticN γ := by
  have hC : 1 ≤ C+2 := by linarith
  obtain ⟨c,hc',estimate⟩ := exponential_cut (show 0 ≤ |γ|/2 by positivity) hC
    (by norm_num : (1 : ℝ) ≤ 7)
  refine ⟨C+2,c,hC,hc',?_,fun _ hk => power_static hc hm hk,?_⟩
  · intro n hn F hg d hd K hk hcap L hl
    exact master_capped hc hm hn hg hd hk hcap hl
  intro β a hb hb2 ha
  obtain ⟨B,hB,cut⟩ := estimate (β/2) a (tailFactor β a) (by positivity)
    (by linarith) ha (le_max_left _ _)
  rw [show |γ| / 2 / (β/2) = |γ| / β by field_simp <;> ring] at cut
  refine ⟨B,hB,?_⟩
  intro n hn F hg d hd
  have := gas_probability n
  obtain ⟨he,hw⟩ := exp_lower hg hb ha
  have hu := fun L hL => master_exponential hc hm hn hg hd hb ha (L := L) hL
  refine ⟨?_,hu,fun hpos => cut _ _ _ hpos hd.1 (by unfold totalExp; linarith) hu⟩
  intro K hk hcap hpos
  refine cut _ _ _ hpos hd.1 ?_ ?_
  · nlinarith [entropy_cap hg.1 hcap]
  intro L hl
  refine (master_capped hc hm hn hg hd hk hcap hl).trans (add_le_add le_rfl ?_)
  have ht := exponential_tail hg.1 hb ha (show 0 < L by linarith)
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ (C+2)*(1+K) by positivity)).trans
    (le_of_eq (by ring))

end Landau
