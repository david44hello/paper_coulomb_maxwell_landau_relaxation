-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LiftAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The flow respects differences of integrable fields, up to null sets. -/
private lemma approx_map_sub {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f g : Field n} (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    S t (f - g) =ᵐ[πN n] S t f - S t g := by
  have hadd := hs.add t ht f ((-1 : ℝ) • g) hf (hg.smul (-1 : ℝ))
  have hscale := hs.scale t ht (-1 : ℝ) g hg
  have hsub : f - g = f + (-1 : ℝ) • g := by
    funext x
    change f x - g x = f x + (-1 : ℝ) * g x
    ring
  rw [hsub]
  filter_upwards [hadd, hscale] with x hx1 hx2
  have hy1 : S t (f + (-1 : ℝ) • g) x = S t f x + S t ((-1 : ℝ) • g) x := hx1
  have hy2 : S t ((-1 : ℝ) • g) x = (-1 : ℝ) * S t g x := hx2
  change S t (f + (-1 : ℝ) • g) x = S t f x - S t g x
  linarith

/-- The flow contracts the L¹ distance of integrable fields. -/
private lemma approx_contract {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) {t : ℝ} (ht : 0 ≤ t)
    {f g : Field n} (hf : Integrable f (πN n)) (hg : Integrable g (πN n)) :
    eLpNorm (S t f - S t g) 1 (πN n) ≤ eLpNorm (f - g) 1 (πN n) := by
  have hdiff : MemLp (f - g) 1 (πN n) :=
    memLp_one_iff_integrable.2 (hf.sub hg)
  rw [← eLpNorm_congr_ae (approx_map_sub hs ht hf hg)]
  exact (hs.contraction 1 le_rfl t ht (f - g) hdiff).2

theorem initial_pass {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} (hs : Generated Q S)
    {F : ℕ → Field n} {G : Field n}
    (hf : ∀ k, Density (πN n) (F k)) (hg : Density (πN n) G)
    (h : Tendsto (fun k => eLpNorm (F k - G) 1 (πN n)) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => eLpNorm (S t (F k) - S t G) 1 (πN n)) atTop (𝓝 0) := by
  have hle : ∀ k, eLpNorm (S t (F k) - S t G) 1 (πN n) ≤ eLpNorm (F k - G) 1 (πN n) :=
    fun k => approx_contract hs ht (density_integrable (hf k)) (density_integrable hg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => by simp) (fun k => hle k)

end Landau
