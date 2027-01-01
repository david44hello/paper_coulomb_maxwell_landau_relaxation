-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FirstSmall

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem fast_entropy (be : RowBakryEmery) (hs : RowSupport) (ht : ThreeSpheres)
    (hn : 4 ≤ n) (C : Spectrum) {F : Field n} (hf : positiveSmooth F) :
    three (fun u v w => entropyAtom F (assemble C u v w)) ≤
      oneRow (fun u => particleAtom (Count n) (rowMeanOne C F u)) +
        ENNReal.ofReal (24 / Count n) * fiberEnergy C (fun x => √(F x)) := by
  have hrow := (smooth_averages (@rowLaw_isometry) _ hn C F hf.1).2
  have hstep := telescope_rows C hf.1.continuous Real.sqrt (atom_meas (Count n))
    (2/((n:ℝ)-1-1)/Count n) (2/((n:ℝ)-2-1)/Count n) (by
      filter_upwards [hs _ hn [] .nil] with u hu
      filter_upwards [hs _ hn [u] (.single hu)] with v hv
      have h := row_bakry be hn (.pair hu hv) (assembly_smooth C hf.1 u v) (fun _ => hf.2.1 _)
      rw [show (([u,v].length:ℕ):ℝ) = 2 by norm_num] at h
      exact h) (by
      filter_upwards [hs _ hn [] .nil] with u hu
      have h := row_bakry be hn (.single hu) (hrow u hu) (positive_rowMean C hf u)
      simp only [List.length_cons,List.length_nil,zero_add,Nat.cast_one] at h
      exact h)
  obtain ⟨h3,h2,_⟩ := (ht _ hn C).2 F hf
  have hc : Count n = (n:ℝ) + 2 := by simp [Count]
  rw [hc] at h3 h2
  have hr := entropy_rows (by exact_mod_cast hn : (4:ℝ) ≤ n) h2 h3
  rw [← hc] at hr
  rw [add_assoc] at hstep
  exact hstep.trans (add_le_add le_rfl hr)

end Landau
