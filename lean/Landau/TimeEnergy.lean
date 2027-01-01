-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LiftAction
public import Landau.DualPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma tep_inner {n : ℕ} {a b : Field n}
    (ha : MemLp a 2 (πN n)) (hb : MemLp b 2 (πN n)) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x ∂πN n := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
  rw [h1, h2, Real.inner_apply]

private lemma tep_pair {n : ℕ} {a b : ℕ → Field n} {a' b' : Field n}
    (ha : ∀ k, MemLp (a k) 2 (πN n)) (ha' : MemLp a' 2 (πN n))
    (hb : ∀ k, MemLp (b k) 2 (πN n)) (hb' : MemLp b' 2 (πN n))
    (hA : Tendsto (fun k => eLpNorm (a k - a') 2 (πN n)) atTop (𝓝 0))
    (hB : Tendsto (fun k => eLpNorm (b k - b') 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, a k x * b k x ∂πN n) atTop
      (𝓝 (∫ x, a' x * b' x ∂πN n)) := by
  have h1 : Tendsto (fun k => (ha k).toLp (a k)) atTop (𝓝 (ha'.toLp a')) :=
    (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha a' ha').2 hA
  have h2 : Tendsto (fun k => (hb k).toLp (b k)) atTop (𝓝 (hb'.toLp b')) :=
    (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'' b hb b' hb').2 hB
  have h3 := Filter.Tendsto.inner (𝕜 := ℝ) h1 h2
  simpa only [tep_inner] using h3

private lemma tep_map_sub {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t) {f g : Field n}
    (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    S t (f - g) =ᵐ[πN n] S t f - S t g := by
  have h1 := hs.add t ht f ((-1 : ℝ) • g) hf (hg.smul (-1 : ℝ))
  have h2 := hs.scale t ht (-1 : ℝ) g hg
  have e : f - g = f + (-1 : ℝ) • g := by
    rw [neg_one_smul ℝ g, sub_eq_add_neg]
  rw [e]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private lemma tep_contr {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t) {f g : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    eLpNorm (S t f - S t g) 2 (πN n) ≤ eLpNorm (f - g) 2 (πN n) := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  have h := tep_map_sub hs ht (hf.integrable one_le_two) (hg.integrable one_le_two)
  exact (eLpNorm_congr_ae h).symm.trans_le
    (hs.contraction 2 one_le_two t ht (f - g) (hf.sub hg)).2

private lemma tep_diff {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t) {f g : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    eLpNorm ((f - S t f) - (g - S t g)) 2 (πN n) ≤
      eLpNorm (f - g) 2 (πN n) + eLpNorm (f - g) 2 (πN n) := by
  have e : (f - S t f) - (g - S t g) = (f - g) - (S t f - S t g) :=
    sub_sub_sub_comm _ _ _ _
  rw [e]
  exact (eLpNorm_sub_le one_le_two).trans
    (add_le_add le_rfl (tep_contr hs ht hf hg))

theorem heat_pair_convergence {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t) {f : ℕ → Field n} {g : Field n}
    (hf : ∀ k, MemLp (f k) 2 (πN n)) (hg : MemLp g 2 (πN n))
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (f k x - S t (f k) x)*f k x ∂πN n) atTop
      (𝓝 (∫ x, (g x - S t g x)*g x ∂πN n)) := by
  have hSf : ∀ k, MemLp (S t (f k)) 2 (πN n) := fun k =>
    (hs.contraction 2 one_le_two t ht (f k) (hf k)).1
  have hSg : MemLp (S t g) 2 (πN n) :=
    (hs.contraction 2 one_le_two t ht g hg).1
  have h2 : Tendsto (fun k => eLpNorm (f k - g) 2 (πN n) +
      eLpNorm (f k - g) 2 (πN n)) atTop (𝓝 0) := by
    have h3 := h.add h
    rwa [add_zero] at h3
  have hA : Tendsto (fun k => eLpNorm ((f k - S t (f k)) - (g - S t g)) 2 (πN n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun k => by simp) (fun k => tep_diff hs ht (hf k) hg)
  have key := tep_pair (a := fun k => f k - S t (f k)) (b := f)
    (a' := g - S t g) (b' := g)
    (fun k => (hf k).sub (hSf k)) (hg.sub hSg) hf hg hA h
  simpa only [Pi.sub_apply] using key

end Landau
