-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Conjugate
public import Landau.PermutationCost
public import Landau.FormPermutation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Uniqueness of the symmetric Markov semigroup associated to an L² form.
The L¹ statement refers to the contractive extensions. -/
def FormUniqueness (n : ℕ) : Prop :=
  ∀ {Q : Field n → ℝ≥0∞} {S U : Flow n}, Generated Q S → Generated Q U →
    ∀ t : ℝ, 0 ≤ t → ∀ F : Field n, Integrable F (πN n) →
      S t F =ᵐ[πN n] U t F

def indexChange (e : Equiv.Perm (Idx n)) : Gas n ≃ᵐ Gas n where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  measurable_toFun := (gas_permute e).measurable
  measurable_invFun := (gas_permute e.symm).measurable

theorem symmetric_form (γ : ℝ) (e : Equiv.Perm (Idx n)) (F : Field n) :
    form γ (F ∘ indexChange e) = form γ F :=
  form_permutation e γ F fun e g => permute_cost e γ g

theorem symmetry_flow (uniq : FormUniqueness n) {γ : ℝ} {S : Flow n}
    (hs : Canonical γ S) (e : Equiv.Perm (Idx n)) (t : ℝ) (ht : 0 ≤ t)
    (F : Field n) (hf : Integrable F (πN n)) :
    S t (fun x => F (x ∘ e)) =ᵐ[πN n] fun x => S t F (x ∘ e) := by
  have hgen : Generated (form γ) S := hs
  have hp : MeasurePreserving (indexChange e) (πN n) (πN n) := gas_permute e
  have hu := generated_conjugate hgen (indexChange e) hp (symmetric_form γ e)
  have h := hp.quasiMeasurePreserving.ae (uniq hu hgen t ht F hf)
  filter_upwards [h] with x hx
  change S t (F ∘ indexChange e) ((indexChange e).symm (indexChange e x)) =
    S t F (indexChange e x) at hx
  rw [MeasurableEquiv.symm_apply_apply] at hx
  exact hx

end Landau
