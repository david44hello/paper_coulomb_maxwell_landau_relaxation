-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.InnerSlopes
public import Landau.OuterSlope
public import Landau.GramVelocity
public import Landau.FrameTangent
public import Landau.FrameDerivative

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem unit_arc (n : ℕ) : UnitArc n := by
  intro L x a hx ha hc ho hp
  obtain ⟨h0,hunit,hd,hs⟩ := direction_velocity hx hc ho hp
  exact ⟨⟨h0,hd,hc,by rw [real_inner_comm]; exact ho,ha⟩,hunit,hs⟩

theorem frame_chain (n : ℕ) : FrameChain n := by
  intro C u v w a b c u' v' w' hu hv hw f hf
  let X := fun t => assemble C (u' t) (v' t) (w' t)
  have hd : HasDerivAt X (assemble C a b c) 0 :=
    assembly_derivative C hu.speed hv.speed hw.speed
  have ht := assemble_tangent C u v w a b c hu.center hv.center hw.center hu.orth hv.orth hw.orth
  have h0 : X 0 = assemble C u v w := by unfold X; rw [hu.start,hv.start,hw.start]
  have hd' := (hf.differentiable (by simp) (X 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he := hd'.deriv
  rw [h0,tangent_derivative f ht] at he
  exact he

theorem transformed_rows (hn : 4 ≤ n) (C : Spectrum) {f : Field n} {T : ℝ → ℝ}
    (hf : Transform f T) : FrameBounds C f T :=
  slope_integration hn C hf
    (fun _ _ _ hu hv hw => last_slope (unit_arc n) (frame_chain n) C hf hu hv hw)
    (fun _ _ hu hv => middle_slope hn (unit_arc n) (frame_chain n) C hf hu hv)
    (fun _ hu => outer_slope hn (unit_arc n) (frame_chain n) C hf hu)

/-- Lemma 2.5. Transport is by explicit rotations of projected Gaussian rows. -/
theorem three_spheres : ThreeSpheres := by
  intro n hn C
  constructor
  · intro f hf
    exact transformed_rows hn C ⟨hf,hf,Or.inl rfl⟩
  · intro F hf
    exact transformed_rows hn C ⟨hf.1,hf.1.sqrt fun x => (hf.2.1 x).ne',
      Or.inr ⟨rfl,hf.2.1⟩⟩

end Landau
