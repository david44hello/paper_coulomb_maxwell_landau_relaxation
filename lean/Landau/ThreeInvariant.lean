-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FiberGradient

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem three_rotate (U : Row n ≃ₗᵢ[ℝ] Row n)
    (hU : ∀ z, (∑ i, U z i) = ∑ i, z i) (f : Row n → Row n → Row n → ℝ≥0∞) :
    three (fun u v w => f (U u) (U v) (U w)) = three f := by
  have hp (L : List (Row n)) (g : Row n → ℝ≥0∞) :
      (∫⁻ z, g (U z) ∂rowLaw L) = ∫⁻ z, g z ∂rowLaw (L.map U) :=
    (rowLaw_isometry L U hU).lintegral_comp_emb U.toHomeomorph.measurableEmbedding g
  unfold three
  have he (u v : Row n) :
      (∫⁻ w, f (U u) (U v) (U w) ∂rowLaw [u,v]) =
      (∫⁻ w, f (U u) (U v) w ∂rowLaw [U u,U v]) := hp [u,v] (f (U u) (U v))
  have hv (u : Row n) :
      (∫⁻ v, ∫⁻ w, f (U u) (U v) w ∂rowLaw [U u,U v] ∂rowLaw [u]) =
      (∫⁻ v, ∫⁻ w, f (U u) v w ∂rowLaw [U u,v] ∂rowLaw [U u]) :=
    hp [u] (fun v => ∫⁻ w, f (U u) v w ∂rowLaw [U u,v])
  simp_rw [he,hv]
  exact hp [] (fun u => ∫⁻ v, ∫⁻ w, f u v w ∂rowLaw [u,v] ∂rowLaw [u])

theorem three_of_frame_constant (hn : 2 ≤ n) (f : Row n → Row n → Row n → ℝ≥0∞)
    (a : ℝ≥0∞)
    (h : ∀ u v w, u ∈ rowSphere [] → v ∈ rowSphere [u] → w ∈ rowSphere [u,v] → f u v w = a) :
    three f = a := by
  have hp (L : List (Row n)) : (∫⁻ _ : Row n, a ∂rowLaw L) = a := by
    have := row_probability L
    simp
  calc
    _ = three (n := n) (fun _ _ _ => a) := by
      apply lintegral_congr_ae
      filter_upwards [rows_supported_two hn .nil] with u hu
      apply lintegral_congr_ae
      filter_upwards [rows_supported_two hn (.single hu)] with v hv
      apply lintegral_congr_ae
      filter_upwards [rows_supported_two hn (.pair hu hv)] with w hw
      exact h u v w hu hv hw
    _ = _ := by unfold three; simp_rw [hp]

end Landau
