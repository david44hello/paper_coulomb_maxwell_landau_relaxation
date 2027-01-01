-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma blob_norm_sq (v : V) (R : ℝ) :
    ‖v - pole R‖ ^ 2 = (v 0 - R)^2 + (v 1)^2 + (v 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [pole, axis, EuclideanSpace.single] <;> ring

private lemma blob_half_sq {x d : ℝ} (hx : |x| ≤ d / 2) :
    x^2 ≤ d^2 / 4 := by
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hs
  linarith only [hs]

private lemma blob_large_ratio {x d : ℝ} (hd : 0 < d)
    (hx : 2 * d ≤ |x|) :
    2 * (1 : ℝ) ≤ x^2 / d^2 := by
  rw [le_div_iff₀ (pow_pos hd 2)]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * d) hx 2
  rw [sq_abs] at hs
  linarith only [hs, sq_nonneg d]

private lemma blob_smooth {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ) (R δ a : ℝ) :
    ContDiff ℝ ∞ (blob ψ R δ a) := by
  let e : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have he : ContDiff ℝ ∞ (fun v : V => v 0) :=
    e.toContinuousLinearMap.contDiff
  have hs : ContDiff ℝ ∞ (fun v : V => v - pole R) :=
    contDiff_id.sub contDiff_const
  have hx : ContDiff ℝ ∞ (fun v : V => v 0 - R) :=
    he.sub contDiff_const
  have hn : ContDiff ℝ ∞ (fun v : V => ‖v - pole R‖^2 / δ^2) := by
    simp only [div_eq_mul_inv]
    exact (hs.norm_sq (𝕜 := ℝ)).mul contDiff_const
  have hq : ContDiff ℝ ∞ (fun v : V => (v 0 - R)^2 / (a * δ)^2) := by
    simp only [div_eq_mul_inv, pow_two]
    exact (hx.mul hx).mul contDiff_const
  exact (hc.smooth.comp hn).mul (hc.smooth.comp hq)

private lemma blob_range {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ) (R δ a : ℝ) (v : V) :
    blob ψ R δ a v ∈ Icc (0:ℝ) 1 := by
  have h₁ := hc.between (‖v - pole R‖^2 / δ^2)
  have h₂ := hc.between ((v 0 - R)^2 / (a * δ)^2)
  unfold blob
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
  calc
    _ ≤ 1 * 1 := mul_le_mul h₁.2 h₂.2 h₂.1 (by norm_num)
    _ = 1 := one_mul 1

private lemma blob_core (h : Regime R δ a) {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ)
    (v : V) (hv : v ∈ innerBox R δ a) :
    blob ψ R δ a v = 1 := by
  have hd := h.thin
  have hr : 0 < R := by linarith [h.large]
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hr hd) h.scale
  have had : 0 < a * δ := mul_pos ha hd
  have had' : a * δ ≤ δ :=
    mul_le_of_le_one_left hd.le (by linarith [h.aspect])
  have hs := pow_le_pow_left₀ had.le had' 2
  rcases hv with ⟨hx, hy, hz⟩
  have hx' := blob_half_sq hx
  have hy' := blob_half_sq hy
  have hz' := blob_half_sq hz
  have hnorm : ‖v - pole R‖^2 / δ^2 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos hd 2), one_mul, blob_norm_sq]
    linarith only [hx', hy', hz', hs, sq_nonneg δ]
  have hcoord : (v 0 - R)^2 / (a * δ)^2 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos had 2), one_mul]
    linarith only [hx', sq_nonneg (a * δ)]
  unfold blob
  rw [hc.one _ hnorm, hc.one _ hcoord, one_mul]

private lemma blob_outside (h : Regime R δ a) {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ)
    (v : V) (hv : v ∉ slab R δ a) :
    blob ψ R δ a v = 0 := by
  have hd := h.thin
  have hr : 0 < R := by linarith [h.large]
  have ha : 0 < a := lt_of_lt_of_le (mul_pos hr hd) h.scale
  have had : 0 < a * δ := mul_pos ha hd
  unfold blob
  by_cases hn : ‖v - pole R‖ ≤ 2 * δ
  · have hx : 2 * (a * δ) ≤ |v 0 - R| := by
      rw [← mul_assoc]
      exact le_of_not_ge (fun hx => hv ⟨hn, hx⟩)
    rw [hc.zero _ (blob_large_ratio had hx), mul_zero]
  · have hx : 2 * δ ≤ |‖v - pole R‖| := by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact le_of_not_ge hn
    rw [hc.zero _ (blob_large_ratio hd hx), zero_mul]

theorem blob_regular (h : Regime R δ a) {ψ : ℝ → ℝ} (hc : MarkCut 1 ψ) :
    ContDiff ℝ ∞ (blob ψ R δ a) ∧ (∀ v, blob ψ R δ a v ∈ Icc (0:ℝ) 1) ∧
    (∀ v ∈ innerBox R δ a, blob ψ R δ a v = 1) ∧ (∀ v ∉ slab R δ a, blob ψ R δ a v = 0) := by
  exact ⟨blob_smooth hc R δ a, blob_range hc R δ a,
    blob_core h hc, blob_outside h hc⟩

end Cluster

end Landau
