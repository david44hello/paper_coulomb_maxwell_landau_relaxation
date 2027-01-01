-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopDualScalar
public import Landau.TopTangent
public import Landau.TopWork
public import Landau.TopReduced
public import Landau.TopPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem remaining_trace {x : Gas n} (hx : x ∈ shell n) (A : Principal x)
    {u : ℝ} (hL : A.L = 3*Count n*(1-u)) : A.B + A.C = 3*Count n*u := by
  linarith only [A.trace,hx.1,hL]

/-- Pair the longitudinal and transverse parts separately. Avoid division
by the small eigenvalue in order to include a collinear configuration. -/
theorem field_dual {x : Gas n} (hx : x ∈ shell n) (A : Principal x)
    {u ε c : ℝ} (hu : u ∈ Icc (0:ℝ) (1/10)) (he : 0 < ε)
    (hc : c ∈ Icc (0:ℝ) 1) (hL : A.L = 3*Count n*(1-u))
    (X : Gas n → Gas n)
    (hX : X x = (-(c/(u+ε))/(2*(1-u))) • sphereGrad topSquare x)
    (hg : grad topSquare x = (2:ℝ) • axproj (A.e 0) x) (w : Gas n) :
    contraction X x w ^ 2 ≤ 20/9 * Count n * (c/(u+ε)) * reducedAt x w := by
  have hp := top_pair x w (A.e 0)
  have hr := top_pair x w (A.e 1)
  have ht := top_pair x w (A.e 2)
  rw [A.val₀,hL] at hp
  rw [A.val₁] at hr
  rw [A.val₂] at ht
  have hwork := top_work A w u
  dsimp only at hwork
  unfold contraction
  rw [hX,top_tangent hx A hg hL]
  simp only [Pi.smul_apply,real_inner_smul_left,← Finset.mul_sum]
  rw [hwork]
  exact top_dual_scalar (count_pos n) he hu hc (A.sorted.1.trans A.sorted.2.1) A.sorted.1
    (remaining_trace hx A hL) (component_nonnegative _ _) (component_nonnegative _ _)
    (component_nonnegative _ _) hp hr ht (top_reduced A hL hx w)

end Landau
