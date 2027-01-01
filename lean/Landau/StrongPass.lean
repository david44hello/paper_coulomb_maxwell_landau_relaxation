-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormDissipation
public import Landau.Conservation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Cofinal sequence of positive regularizations inside the prescribed range. -/
def level (k : ℕ) := ((k:ℝ)+1)⁻¹

theorem level_range (k : ℕ) : level k ∈ Ioc (0:ℝ) 1 := by
  unfold level
  refine ⟨by positivity,?_⟩
  rw [inv_le_one₀ (by positivity)]
  simp

theorem level_antitone : Antitone level := by
  intro i j hij
  unfold level
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1) (by gcongr)

theorem level_tendsto : Tendsto level atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 (0:ℝ))
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0))
  · exact Eventually.of_forall fun k => (level_range k).1

theorem strong_pass {S : ℝ → Flow n} {P : Flow n} (hh : strongCompact S P)
    {F : Field n} (hf : MemLp F 2 (πN n)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => eLpNorm (S (level k) t F - P t F) 1 (πN n)) atTop (𝓝 0) := by
  have := gas_probability n
  have h := (hh F hf (t+1) (by linarith)).comp level_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => bot_le) ?_
  intro k
  have ha : eLpNorm (S (level k) t F - P t F) 1 (πN n) ≤
      eLpNorm (S (level k) t F - P t F) 2 (πN n) :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  exact ha.trans (le_iSup (fun s : Icc (0:ℝ) (t+1) =>
    eLpNorm (S (level k) s.val F - P s.val F) 2 (πN n)) ⟨t,ht,by linarith⟩)

theorem rates_sup {γ : ℝ} (hg : γ ≤ 0) (F : Field n) :
    rate (form γ) F = ⨆ k : ℕ, rate (regularForm γ (level k)) F := by
  let f := fun x => √(F x)
  have h := monotone_form hg f
  have he : form γ f = ⨆ k, regularForm γ (level k) f := by
    rw [h.2]
    apply le_antisymm
    · apply iSup_le
      intro ε
      obtain ⟨k,hk⟩ := (level_tendsto.eventually
        ((gt_mem_nhds ε.property.1 : Iio ε.val ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds)).exists
      exact le_iSup_of_le k (h.1 (level_range k) ε.property hk.le)
    · apply iSup_le
      intro k
      exact le_iSup (fun e : Ioc (0:ℝ) 1 => regularForm γ e.val f)
        ⟨level k,level_range k⟩
  unfold rate
  rw [he, ENNReal.mul_iSup]

end Landau
