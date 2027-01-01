-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RelaxAssembly
public import Landau.CoreFluxBound
public import Landau.CoreFluxLimit
public import Landau.CoreFluxSub
public import Landau.CoreRelaxUpper

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞} {γ ε : ℝ}

private theorem convergent_flux (h : PreEnergy q) (u : ℕ → Field n)
    {f : Field n} (hf : MemLp f 2 (πN n)) (hr : relaxedForm q f ≠ ⊤) (hu : Recovers q f u)
    (i j : Idx n) (hb : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Field n, ContDiff ℝ ∞ v →
      eLpNorm (rotation v i j) 2 (πN n) ^ 2 ≤ C * q v) :
    ∃ g : Gas n → V, MemLp g 2 (πN n) ∧
      Tendsto (fun k => eLpNorm (rotation (u k) i j - g) 2 (πN n)) atTop (𝓝 0) := by
  apply flux_limit (fun k => shell_bounded (rotation_cont (hu.1 k) i j) 2)
  obtain ⟨C,hC,hb⟩ := hb
  have ht := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp (cauchy h f u hf hr hu)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro p
  dsimp only [Function.comp_apply]
  rw [← rotation_sub (hu.1 p.1) (hu.1 p.2)]
  exact hb _ ((hu.1 p.1).sub (hu.1 p.2))

theorem regular_relaxation (γ : ℝ) (he : 0 < ε) (f : Field n) (hf : MemLp f 2 (πN n)) :
    regularForm γ ε f = relaxedForm (ClosureForm.pure γ ε) f := by
  refine le_antisymm ?_ (upper_regular γ he f)
  by_cases hr : relaxedForm (ClosureForm.pure γ ε) f = ⊤
  · exact le_top.trans_eq hr.symm
  obtain ⟨u,hu⟩ := recovery (nearby _) f hf hr
  have hpre : PreEnergy (ClosureForm.pure (n := n) γ ε) := pre_energy n γ he 0
  choose g hm hl using fun i j =>
    convergent_flux hpre u hf hr hu i j (rotation_estimate γ he i j)
  have hg : InGraph f g := ⟨hf,hm,u,hu.1,hu.2.1,hl⟩
  rw [regular_unique hg (fun _ hg' => unique_rotation hg hg') γ ε]
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Count n/4))
    (regular_cost_convergence he γ u hu.1 hm hl) (by simp)
  have hlim := hu.2.2
  simp only [ClosureForm.pure,ellipticCore,ENNReal.ofReal_zero,zero_mul,add_zero] at hlim
  exact (tendsto_nhds_unique ht hlim).le

theorem regular_generated (rep : FormRepresentation) (n : ℕ) (γ : ℝ) (he : 0 < ε) :
    ∃ S : Flow n, Generated (regularForm γ ε) S := by
  obtain ⟨S,hs⟩ := relax_generate rep (pre_energy n γ he 0)
  refine ⟨S,{ hs with quadratic := ?_ }⟩
  intro f hf
  exact (regular_relaxation γ he f hf).trans (hs.quadratic f hf)

end ClosureForm

end Landau
