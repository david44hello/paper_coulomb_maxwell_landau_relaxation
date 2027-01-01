-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSymmetry
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem transfer_limit (uniq : FormUniqueness n) {γ : ℝ} {S S' : Flow n}
    (hs : Canonical γ S) (hs' : Canonical γ S') (hl : regularLimits γ S) :
    regularLimits γ S' := by
  obtain ⟨P,hP,hc⟩ := hl
  refine ⟨P,hP,?_⟩
  intro f hf T ht
  have := gas_probability n
  have hi := hf.integrable (by norm_num)
  have hgen : Generated (form γ) S := hs
  refine (hc f hf T ht).congr' (Eventually.of_forall fun ε => ?_)
  apply iSup_congr
  intro s
  apply eLpNorm_congr_ae
  filter_upwards [uniq hgen hs' _ s.property.1 f hi] with x hx
  simp only [Pi.sub_apply,hx]

end Landau
