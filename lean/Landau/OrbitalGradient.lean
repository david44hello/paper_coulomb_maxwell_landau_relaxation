-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FiberGradient
public import Landau.MatrixViaQuadratic
public import Landau.Base

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem frame_covariance (C : Spectrum) {u v w a b c : Row n}
    (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u]) (hw : w ∈ rowSphere [u,v])
    (ha : a ∈ rowSphere []) (hb : b ∈ rowSphere [a]) (hc : c ∈ rowSphere [a,b]) :
    covariance (assemble C u v w) = covariance (assemble C a b c) := by
  apply covariance_eq_of_polarization
  intro z
  exact (frame_second C u v w hu.1 hv.1 hw.1 (hv.2.2 u (by simp))
    (hw.2.2 u (by simp)) (hw.2.2 v (by simp)) z).trans
      (frame_second C a b c ha.1 hb.1 hc.1 (hb.2.2 a (by simp))
        (hc.2.2 a (by simp)) (hc.2.2 b (by simp)) z).symm

theorem projected_round (P : CovarianceLaw n) (hn : 2 ≤ n)
    {f : Field n} (hf : ContDiff ℝ ∞ f) {T : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ (T ∘ avg P.K f)) :
    round (T ∘ avg P.K f) ≤ 2 * reduced (T ∘ avg P.K f) := by
  apply fiber_gradient P hn ht
  intro C u v w hu hv hw a b c ha hb hc
  have h₁ := assembled_shell C u v w hu.1 hv.1 hw.1 hu.2.1 hv.2.1 hw.2.1
  have h₂ := assembled_shell C a b c ha.1 hb.1 hc.1 ha.2.1 hb.2.1 hc.2.1
  exact congrArg T ((P.marginal f hf).2.1 _ h₁ _ h₂ (frame_covariance C hu hv hw ha hb hc))

def CovarianceLaw.contracts (P : CovarianceLaw n) : Prop :=
  ∀ (f : Field n) (T : ℝ → ℝ), Transform f T →
    reduced (T ∘ avg P.K f) ≤ reduced (T ∘ f)

theorem projected_of_contraction (P : CovarianceLaw n) (hn : 2 ≤ n)
    (h : P.contracts) : P.transfer := by
  constructor
  · intro F hf
    have hp := P.preserve_positive hf
    have hs : ContDiff ℝ ∞ (Real.sqrt ∘ avg P.K F) :=
      hp.1.sqrt fun x => (hp.2.1 x).ne'
    have ht : Transform F Real.sqrt :=
      ⟨hf.1,hf.1.sqrt fun x => (hf.2.1 x).ne',Or.inr ⟨rfl,hf.2.1⟩⟩
    exact (projected_round P hn hf.1 hs).trans (mul_le_mul_right (h F _ ht) _)
  · intro f hf
    have hs : ContDiff ℝ ∞ (id ∘ avg P.K f) := (P.marginal f hf).1
    exact (projected_round P hn hf hs).trans
      (mul_le_mul_right (h f id ⟨hf,hf,Or.inl rfl⟩) _)

end Landau
