-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Integration
public import Landau.LimitForm
public import Landau.Quadratic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

/-- Uniqueness of the closed rotational derivative. -/
theorem unique_rotation {f : Field n} {g g' : Flux n}
    (hg : InGraph f g) (hg' : InGraph f g') :
    ∀ i j, g i j =ᵐ[πN n] g' i j :=
  weak_unique (angular_ibp n) hg _ hg'

/-- Monotone limit in Lemma 4.1(b), including the equality with the
singular integral outside the form domain. -/
theorem monotone_form {γ : ℝ} (hγ : γ ≤ 0) (f : Field n) :
    AntitoneOn (fun ε => regularForm γ ε f) (Ioc 0 1) ∧
    form γ f = ⨆ ε : Ioc (0:ℝ) 1, regularForm γ ε.val f :=
  ⟨fun _ _ _ _ hab => regular_form_mono hγ hab f, form_limit (angular_ibp n) hγ f⟩

theorem production_form (γ : ℝ) (F : Field n) :
    production γ F = ENNReal.ofReal (4 / Count n) *
      form γ (fun x => √(F x)) := by
  have hp := count_pos n
  unfold form production
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 4 / Count n * (Count n / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- Lemma 2.2, integrated inequalities for smooth extensions. -/
theorem quadratic_consequences {f F : Field n} (hf : ContDiff ℝ ∞ f)
    (hF : ContDiff ℝ ∞ (fun x => √(F x))) :
    reduced f ≤ ENNReal.ofReal ((Count n-1)/Count n) * form 0 f ∧
    reduced (fun x => √(F x)) ≤ ENNReal.ofReal ((Count n-1)/4) * production 0 F := by
  have hg := smooth_in_graph hf
  have hp := count_pos n
  have hq : form 0 f = smoothEnergy f := by
    rw [form_unique hg (weak_unique (angular_ibp n) hg), energy_ordered hf,
      smoothD, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show Count n / 4 * (4 / Count n) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  rw [hq, smooth_production (angular_ibp n) hF]
  exact ⟨(reduced_bound f).1, (reduced_bound _).2⟩

end Landau
