-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EulerAction
public import Landau.DualError
public import Landau.EtaBasic
public import Landau.DualPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Integrate a generator bound by a finite time grid, uniformly in the left endpoint. -/
theorem bounded_test {S : Flow n} {γ b c : ℝ} (hs : Canonical γ S)
    (hb : 0 ≤ b) (hc : 0 ≤ c) {v g : Field n}
    (hv : hasGenerator S v g) (hp : (0 : Field n) ≤ᵐ[πN n] v)
    (hg : ∀ᵐ x ∂πN n, g x ≤ b - c * v x)
    (u : Field n) (hu : MemLp u 2 (πN n)) (hn : (0 : Field n) ≤ᵐ[πN n] u) :
    TestEstimate S u v b c := by
  have := gas_probability n
  have hbase : 0 ≤ pairing u v := by
    apply integral_nonneg_of_ae
    filter_upwards [hn,hp] with x hx hy
    exact mul_nonneg hx hy
  have grid := euler_action (H := fun s => pairing (S s u) v)
    (integral_nonneg_of_ae hn) hb hc (by rw [hs.start]; exact hbase)
  rw [hs.start] at grid
  apply grid
  intro ε he
  filter_upwards [dual_error hs hu hv he, self_mem_nhdsWithin] with δ hδ hpos
  intro s hss
  have hδ' : 0 < δ := hpos
  have hw := (hs.contraction 2 (by norm_num) s hss u hu).1
  have hw' := hs.positive s hss u (hu.integrable (by norm_num)) hn
  have hle := dual_drift hw hw' hv.2.1 hv.1 hg
  rw [pairing_mass hs hu hss] at hle
  rw [pairing_semigroup hs hu hv.1 hss hδ'.le, pairing_error hs hδ' hw hv.1 hv.2.1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hle (hδ s hss)) hδ'.le)

end Landau
