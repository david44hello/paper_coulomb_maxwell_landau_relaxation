-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TraceJet

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ}

scoped instance flatHaar (n : ℕ) : (flatVol n).IsAddHaarMeasure := by
  unfold flatVol
  infer_instance

def bump (n k : ℕ) : ContDiffBump (0 : Gas n) where
  rIn := 1 / ((k:ℝ)+2)
  rOut := 2 / ((k:ℝ)+2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr <;> norm_num

def kernel (n k : ℕ) := (bump n k).normed (flatVol n)

def avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Gas n → E) : Gas n → E :=
  kernel n k ⋆[lsmul ℝ ℝ, flatVol n] f

def sizeSq {E : Type} [NormedAddCommGroup E] (f : Gas n → E) : Field n :=
  fun x => ‖f x‖ ^ 2

def truncJet (R : ℝ) (u : Field n) (G : Gas n → Gas n) : Gas n → TraceL2.Jet n :=
  (Metric.ball (0 : Gas n) (R+1)).indicator (fun x => (u x, G x))

end Mollify

end Landau
