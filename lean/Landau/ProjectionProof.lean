-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ProjectionJensen
public import Landau.RotatedSpectrum
public import Landau.SevenProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem orbit_preserves {P : CovarianceLaw n} (R : OrbitLaw P) :
    PreservesMatrices P := by
  intro x _
  let M := fun (y : Gas n) (e : V) => (∑ i, inner ℝ (y i) e ^ 2) / Count n
  have hmeas : MeasurableSet {y : Gas n | ∀ e : V, M y e = M x e} := by
    rw [setOf_forall]
    have hc (e : V) : Continuous (fun y => M y e) := by unfold M; fun_prop
    exact (isClosed_iInter fun e => isClosed_eq (hc e) continuous_const).measurableSet
  rw [R.push]
  apply (ae_map_iff (act_eval_meas x).aemeasurable hmeas).mpr
  filter_upwards [R.orthogonal] with U hU
  exact act_covariance U hU x

/-- The measure-theoretic part of the covariance disintegration. -/
def OrbitRepresentation : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : CovarianceLaw n, Nonempty (OrbitLaw P)

theorem projected (h : OrbitRepresentation) : Projected := by
  intro n hn
  obtain ⟨P,⟨R⟩⟩ := h n hn
  exact ⟨P,projection_by_rows hn (orbit_preserves R) (orbit_contracts R)⟩

theorem static_geometry (h : OrbitRepresentation) (field : HardyField)
    (be : RoundBakryEmery) (pc : RoundPoincare)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : SevenSobolev) (rows : RowPowerSobolev) :
    MaxwellLSI Cabs ∧ Seven 39 1860 ∧
      ∀ γ : ℝ, γ ≤ 0 → Unconditional Cabs γ := by
  have hP := projected h
  obtain ⟨_,_,_,_,hm,hd⟩ := maxwell_tower be pc ber pcr sob hP field
  exact ⟨hm,seven_proof hP field s7 rows,hd⟩

end Landau
