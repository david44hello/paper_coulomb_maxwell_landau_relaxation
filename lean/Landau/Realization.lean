-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GeneratorLimitProof
public import Landau.MarkovInputs
public import Landau.ResolventProof
public import Landau.EvolutionProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ} {γ : ℝ}

theorem generator_mem {G : ℝ → Field n} {g : Field n}
    (hG : ∀ ε ∈ Ioc (0:ℝ) 1, MemLp (G ε) 2 (πN n))
    (hl : Tendsto (fun ε => eLpNorm (G ε - g) 2 (πN n)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    MemLp g 2 (πN n) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 ∧ eLpNorm (G ε - g) 2 (πN n) < ⊤ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hl.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤))] with ε hε hε' ht
    exact ⟨⟨hε,le_of_lt hε'⟩,ht⟩
  obtain ⟨ε,hε,ht⟩ := hev.exists
  have h := hG ε hε
  have hsub : MemLp (G ε - g) 2 (πN n) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr ht
  simpa only [sub_sub_cancel] using h.sub hsub

def RegularFamily (n : ℕ) (γ : ℝ) : Prop :=
  ∀ ε ∈ Ioc (0:ℝ) 1, (∃ P : Flow n, Generated (regularForm γ ε) P ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → hasGenerator P (radial φ) (drift γ ε φ)) ∧
    ∀ δ ∈ Ioc (0:ℝ) 1, ∃ S : Flow n, Generated (relaxedForm (ellipticCore γ ε δ)) S

theorem realize (theory : MarkovTheory) (tk : TrotterKato n)
    (mono : MonotoneGeneration)
    (hγ : -3 ≤ γ) (hg : γ ≤ 0) (family : RegularFamily n γ) :
    (∃ S : Flow n, Canonical γ S ∧ regularLimits γ S) ∧
    ∀ S : Flow n, Canonical γ S → radialLimit γ S := by
  classical
  have hm := monotone_limit n (show -4 ≤ γ by linarith) hg
  have hex (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) :
      ∃ P : Flow n, Generated (regularForm γ ε) P ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → hasGenerator P (radial φ) (drift γ ε φ) :=
    (family ε he).1
  choose! P hp hgen using hex
  have hreg (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) :=
    generated_lsc (hp ε he)
  have hup := increasing_resolvents hg hreg
  obtain ⟨S,hs⟩ := mono n (regularForm γ) (form γ) (fun ε he => ⟨_,hp ε he⟩) hm.1 hm.2
  have hstrong (U : Flow n) (hu : Canonical γ U) : strongCompact P U :=
    tk (fun ε he => ⟨hp ε he,theory.resolvent (hp ε he)⟩) hu
      (theory.resolvent hu) hup
  constructor
  · refine ⟨S,hs,P,?_,hstrong S hs⟩
    intro ε he
    choose! R hr using (family ε he).2
    refine ⟨hp ε he,R,hr,?_⟩
    exact tk (fun δ hd => ⟨hr δ hd,theory.resolvent (hr δ hd)⟩)
      (hp ε he) (theory.resolvent (hp ε he)) (decreasing_resolvents he.1 (hreg ε he))
  · intro U hu φ hφ
    have hl := radial_convergence (n := n) hγ hg hφ
    have hG (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) := hgen ε he φ hφ
    have hmem := generator_mem (fun ε he => (hG ε he).2.1) hl
    exact ⟨GeneratorLimit.pass_to_limit n _ _ P U hp hu (hstrong U hu) _ _ _ hG hmem hl,hl⟩

end Landau
