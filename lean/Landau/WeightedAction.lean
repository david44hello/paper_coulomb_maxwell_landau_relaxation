-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.JensenMarkov
public import Landau.EtaBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem weighted_pair {n : ℕ} {γ b c : ℝ} {S : Flow n} (hs : Canonical γ S)
    {W : Field n} (hw : MemLp W ⊤ (πN n)) (hn : (0 : Field n) ≤ᵐ[πN n] W)
    {F : Field n} (hg : Good F)
    (he : TestEstimate S (fun x => eta (F x)) W b c)
    {t : ℝ} (ht : 0 ≤ t) (hgt : Good (S t F)) :
    weighted (S t F) W ≤ weighted F W + actionBound b c t * h (πN n) F := by
  obtain ⟨hi, _, hmass⟩ := eta_data hg.1 hg.2.2
  have hit := (eta_data hgt.1 hgt.2.2).1
  have hF : MemLp (fun x => eta (F x)) 1 (πN n) :=
    memLp_one_iff_integrable.mpr hi
  have hFt : MemLp (fun x => eta (S t F x)) 1 (πN n) :=
    memLp_one_iff_integrable.mpr hit
  have hgen : Generated (form γ) S := hs
  have hS := (hgen.contraction 1 le_rfl t ht _ hF).1
  have hleft : Integrable (fun x => eta (S t F x) * W x) (πN n) :=
    hFt.integrable_mul hw
  have hright :
      Integrable (fun x => S t (fun y => eta (F y)) x * W x) (πN n) :=
    hS.integrable_mul hw
  have hcomp :
      (∫ x, eta (S t F x) * W x ∂πN n) ≤
        pairing (S t (fun x => eta (F x))) W := by
    unfold pairing
    apply integral_mono_ae hleft hright
    filter_upwards [semigroup_eta hs hg.1 hg.2.2 ht, hn] with x hx hwx
    exact mul_le_mul_of_nonneg_right hx hwx
  have hbound := he t ht
  rw [hmass] at hbound
  have hcount : 0 ≤ Count n := by
    unfold Count
    positivity
  unfold weighted h
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hcomp.trans hbound) hcount

end Landau
