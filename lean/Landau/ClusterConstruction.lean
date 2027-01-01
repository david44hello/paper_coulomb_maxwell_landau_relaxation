-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterNormalize
public import Landau.ClusterMass
public import Landau.ClusterVolumeScale
public import Landau.ClusterBox
public import Landau.ClusterProfile
public import Landau.ClusterBlobGrad
public import Landau.MarkCutExists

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

theorem profile_exists (h : Regime R δ a) :
    ∃ f, Profile R δ a f := by
  obtain ⟨ψ,hψ⟩ := mark_cut_exists zero_lt_one
  obtain ⟨hs,hb,hc,ho⟩ := blob_regular h hψ
  exact ⟨blob ψ R δ a,hs,hb,hc,ho,blob_slope h hψ⟩

def normalizedRoot (A : Finset (Idx n)) (f : V → ℝ) :=
  scaleRoot (packet A f) (normMass (packet A f))

def candidate (A : Finset (Idx n)) (f : V → ℝ) (p : ℝ) :=
  mix (normalizedRoot A f) p

theorem packet_mass (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (hm : -log (a * δ^3) ≤ 16*R^2) :
    exp (-Count n) ≤ normMass (packet A f) := by
  obtain ⟨hbox,hvol⟩ := box_volume h
  exact (mass_combine h hA hm).trans (mass_lower_core hp h hA hf hbox hvol)

theorem candidate_data (hf : Profile R δ a f) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hZ : exp (-Count n) ≤ normMass (packet A f)) :
    ContDiff ℝ ∞ (candidate A f p) ∧ (∀ x, 0 < candidate A f p x) ∧
    Good (candidate A f p) ∧ Capped (πN n) (candidate A f p) 1 ∧
    h (πN n) (candidate A f p) ≤ 1 := by
  obtain ⟨hs,hm⟩ := scaled_root_data (packet_smooth hf.smooth A) ((exp_pos _).trans_le hZ)
  obtain ⟨hsm,hpos,hg⟩ := mix_data hs hm hp hp'
  exact ⟨hsm,hpos,hg,mix_entropy hs hm hp hp' (scaled_cap hf hZ)⟩

theorem candidate_test (hf : Profile R δ a f) (p : ℝ)
    (hZ : 0 < normMass (packet A f)) {g : Field n}
    (hg : Measurable g) (hi : Integrable g (πN n))
    (hs : ∀ (e : Equiv.Perm (Idx n)) x, g (x ∘ e) = g x) :
    (∫ x, candidate A f p x * g x ∂πN n) =
      (1-p) * (∫ x, g x ∂πN n) + p * ((normMass (packet A f))⁻¹ * shellTest (packet A f) g) := by
  obtain ⟨hu,_⟩ := scaled_root_data (packet_smooth hf.smooth A) hZ
  rw [← scaled_test _ _ hZ]
  exact mix_integral hu p hg hi hs

end Cluster

end Landau
