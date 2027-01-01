-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterBounds
public import Landau.ClusterCoreMass

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem mass_lower_core (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (hi : MeasurableSet (innerBox R δ a))
    (hv : volume.real (innerBox R δ a) = a*δ^3) :
    exp (-(Count n/2)) * (a*δ^3)^A.card ≤ normMass (packet A f) := by
  have ha := h.bounds.2.1
  have hd := h.thin
  have hvp : 0 < volume.real (innerBox R δ a) := hv.symm ▸ (by positivity : 0 < a*δ^3)
  have hfin : volume (innerBox R δ a) ≠ ⊤ := by
    intro he
    simp only [Measure.real,he,ENNReal.toReal_top,lt_self_iff_false] at hvp
  obtain ⟨hc,hvol⟩ := data_core_volume A hi hfin
  let X := {y : Data A | ∀ i, y i ∈ innerBox R δ a}
  have heq : volume.real X = (a*δ^3)^A.card := hvol.trans (by rw [hv])
  have hX : volume X ≠ ⊤ := by
    intro htop
    have hpos : 0 < volume.real X := heq.symm ▸ (by positivity : 0 < (a*δ^3)^A.card)
    simp only [Measure.real,htop,ENNReal.toReal_top,lt_self_iff_false] at hpos
  obtain ⟨hint,he⟩ := projected_mass hp hf hA
  rw [he,← heq,mul_comm]
  have h0 : Integrable (X.indicator (fun _ => exp (-(Count n/2)))) volume :=
    (integrable_indicator_iff hc).mpr (integrableOn_const hX)
  have h1 : (∫ y, X.indicator (fun _ => exp (-(Count n/2))) y) =
      volume.real X * exp (-(Count n/2)) := integral_indicator_const _ hc
  rw [← h1]
  apply integral_mono h0 hint
  intro y
  by_cases hy : y ∈ X
  · rw [Set.indicator_of_mem hy,weightedData]
    have hcore : ∀ i, f (y i) = 1 := fun i => hf.core _ (hy i)
    have hconf : confined R δ a y := by
      intro i
      by_contra hy'
      exact zero_ne_one ((hf.outside _ hy').symm.trans (hcore i))
    have hj : joint f y = 1 := by simp [joint,hcore]
    rw [hj,mul_one]
    exact (confined_reference h hA r hconf).1
  rw [Set.indicator_of_notMem hy,weightedData]
  exact mul_nonneg (reference_nonneg _ _) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

end Cluster

end Landau
