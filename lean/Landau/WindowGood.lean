-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowScale
public import Landau.WindowRestore
public import Landau.WindowTail

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem empirical_good {n : ℕ} {K δ L r : ℝ} {a : V → ℝ}
    (hk : 0 < K) (ha : ∀ u v : V, |a u - a v| ≤ K*‖u-v‖) (hd : δ ≤ 1/4)
    (hL : 48 ≤ L) {v : Gas n} (hv : sampleStats v ∈ tempWindow δ)
    (he : r+3*K*δ ≤ empirical a v) (hb : empirical (energyTail (L/6)) v ≤ 1/3) :
    gasRadial v ∈ goodTest n a r L := by
  obtain ⟨hx, hrestore⟩ := restore_window hd hv
  refine ⟨?_, ?_⟩
  · change r ≤ empirical a (gasRadial v)
    have htest := (abs_le.mp (window_scale hk ha hv hd hx)).2
    rw [hrestore] at htest
    linarith only [he, htest]
  · have hm : 0 < Count n := by
      unfold Count
      positivity
    have hL' : 6 ≤ L := by linarith only [hL]
    unfold empirical at hb
    have hsum := (div_le_iff₀ hm).mp hb
    have htail : (∑ i, energyTail L (gasRadial v i)) ≤
        4 * ∑ i, energyTail (L/6) (affineTest (sampleStats v) (gasRadial v) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact window_tail hL' hv hd (gasRadial v i)
    rw [hrestore] at htail
    intro hbad
    change 3 / 2 * Count n < ∑ i, energyTail L (gasRadial v i) at hbad
    linarith only [hm, hsum, htail, hbad]

end Landau
