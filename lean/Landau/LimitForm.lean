-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GraphUnique
public import Landau.TestSeparation
public import Landau.FormUnique
public import Landau.CostLimit
public import Landau.SmoothSum
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem weak_unique (h : IBP n) {f : Field n} {g : Flux n}
    (hg : InGraph f g) (g' : Flux n) (hg' : InGraph f g') :
    ∀ i j, g i j =ᵐ[πN n] g' i j :=
  graph_unique h test_separate hg hg'

theorem form_limit (h : IBP n) {γ : ℝ} (hγ : γ ≤ 0) (f : Field n) :
    form γ f = ⨆ ε : Ioc (0:ℝ) 1, regularForm γ ε.val f := by
  refine le_antisymm ?_ (iSup_le fun ε => regular_form_bound hγ ε.property.1.le f)
  by_cases he : ∃ g, InGraph f g
  · obtain ⟨g,hg⟩ := he
    have hu := weak_unique h hg
    rw [form_unique hg hu, cost_limit hγ hg.2.1, ENNReal.mul_iSup]
    refine iSup_le fun k => ?_
    have hε : ((k:ℝ)+1)⁻¹ ∈ Ioc (0:ℝ) 1 := by
      exact ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
    refine le_trans ?_ (le_iSup (fun ε : Ioc (0:ℝ) 1 => regularForm γ ε.val f) ⟨_,hε⟩)
    exact (regular_unique hg hu γ _).ge
  · have hem : IsEmpty {g : Flux n // InGraph f g} :=
      ⟨fun g => he ⟨g.val,g.property⟩⟩
    refine le_trans ?_ (le_iSup (fun ε : Ioc (0:ℝ) 1 => regularForm γ ε.val f)
      ⟨1,zero_lt_one,le_rfl⟩)
    simp only [form, regularForm, iInf_of_empty, le_refl]

theorem smooth_in_graph {f : Field n} (hf : ContDiff ℝ ∞ f) :
    InGraph f (rotation f) := by
  refine ⟨shell_bounded hf.continuous _,fun i j =>
    shell_bounded (rotation_cont hf i j) _,fun _ => f,fun _ => hf,?_,?_⟩
  · simp
  · intros; simp

theorem smooth_production (h : IBP n) {F : Field n}
    (hf : ContDiff ℝ ∞ (fun x => √(F x))) :
    production 0 F = smoothD (fun x => √(F x)) := by
  let u := fun x => √(F x)
  have hg := smooth_in_graph hf
  have hq := form_unique hg (weak_unique h hg) 0
  have hp := count_pos n
  have hc : ENNReal.ofReal (Count n/4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  change ENNReal.ofReal (Count n/4) * production 0 F =
    ENNReal.ofReal (Count n/4) * cost 0 (rotation u) at hq
  rw [← energy_ordered hf]
  have he := congrArg (fun t => (ENNReal.ofReal (Count n/4))⁻¹ * t) hq
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] using he

end Landau
