-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DirichletEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace EnergyProof
variable {n : ℕ} {S : Flow n} {Q : Field n → ℝ≥0∞}

private lemma quotient_nonneg {t : ℝ} (hp : ReversiblePair S t) (ht : 0 < t)
    {u : Field n} (hu : MemLp u 2 (πN n)) :
    0 ≤ increment S t u u / t := by
  obtain ⟨J, _, _, hJ⟩ := hp
  have hpos : 0 ≤ 2 * increment S t u u := by
    rw [← (hJ u u hu hu).2]
    apply integral_nonneg
    intro z
    exact mul_self_nonneg _
  apply div_nonneg _ ht.le
  linarith only [hpos]

private lemma increment_sum {t : ℝ} (hp : ReversiblePair S t)
    {f g : Field n} (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    increment S t (f + g) (f + g) + increment S t (f - g) (f - g) =
      (increment S t f f + increment S t f f) +
      (increment S t g g + increment S t g g) := by
  obtain ⟨J, _, _, hJ⟩ := hp
  let D : Field n → Gas n × Gas n → ℝ :=
    fun u z => (u z.1 - u z.2) * (u z.1 - u z.2)
  have hD (u : Field n) (hu : MemLp u 2 (πN n)) :
      Integrable (D u) J ∧
      (∫ z, D u z ∂J) = 2 * increment S t u u :=
    hJ u u hu hu
  obtain ⟨hif, hef⟩ := hD f hf
  obtain ⟨hig, heg⟩ := hD g hg
  obtain ⟨hip, hep⟩ := hD (f + g) (hf.add hg)
  obtain ⟨him, hem⟩ := hD (f - g) (hf.sub hg)
  have hfg : Integrable (fun z => D f z + D g z) J :=
    hif.add hig
  have hsum :
      (∫ z, D (f + g) z ∂J) + (∫ z, D (f - g) z ∂J) =
        2 * ((∫ z, D f z ∂J) + (∫ z, D g z ∂J)) := by
    rw [← integral_add hip him, ← integral_add hif hig, two_mul,
      ← integral_add hfg hfg]
    apply integral_congr_ae
    filter_upwards with z
    simp only [D, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hep, hem, hef, heg] at hsum
  linarith only [hsum]

private lemma quotient_sum {t : ℝ} (hp : ReversiblePair S t) (ht : 0 < t)
    {f g : Field n} (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    ENNReal.ofReal (increment S t (f + g) (f + g) / t) +
      ENNReal.ofReal (increment S t (f - g) (f - g) / t) =
      (ENNReal.ofReal (increment S t f f / t) +
        ENNReal.ofReal (increment S t f f / t)) +
      (ENNReal.ofReal (increment S t g g / t) +
        ENNReal.ofReal (increment S t g g / t)) := by
  have hfn := quotient_nonneg hp ht hf
  have hgn := quotient_nonneg hp ht hg
  have hpn := quotient_nonneg hp ht (hf.add hg)
  have hmn := quotient_nonneg hp ht (hf.sub hg)
  rw [← ENNReal.ofReal_add hpn hmn,
    ← ENNReal.ofReal_add hfn hfn,
    ← ENNReal.ofReal_add hgn hgn,
    ← ENNReal.ofReal_add (add_nonneg hfn hfn) (add_nonneg hgn hgn)]
  simp only [← add_div, increment_sum hp hf hg]

theorem quadratic (th : MarkovTheory) (hs : Generated Q S)
    (f g : Field n) (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    Q (f+g) + Q (f-g) = 2 * Q f + 2 * Q g := by
  have hplus := th.form_limit hs (f + g) (hf.add hg)
  have hminus := th.form_limit hs (f - g) (hf.sub hg)
  have hF := th.form_limit hs f hf
  have hG := th.form_limit hs g hg
  have hleft := hplus.add hminus
  have hright := (hF.add hF).add (hG.add hG)
  rw [two_mul, two_mul]
  refine tendsto_nhds_unique hleft (hright.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  exact (quotient_sum (th.pair hs t ht) ht hf hg).symm

end EnergyProof

end Landau
