-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma action_mesh {t c : ℝ} (ht : 0 < t) {P : ℝ → Prop}
    (hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), P δ) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧ (n : ℝ) * δ = t ∧ c * δ ≤ 1 ∧ P δ := by
  have hlim : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat t
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < t / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_pos ht (by exact_mod_cast hn)
  have hright : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩
  have hclim : Tendsto (fun n : ℕ => c * (t / (n : ℝ))) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul hlim
  have hsmall : ∀ᶠ n : ℕ in atTop, c * (t / (n : ℝ)) < 1 :=
    (tendsto_order.1 hclim).2 1 (by simp)
  obtain ⟨n, hn, hs, hp'⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hsmall.and (hright.eventually hp))).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨n, t / (n : ℝ), div_pos ht hn', ?_, hs.le, hp'⟩
  rw [mul_comm, div_mul_cancel₀ _ hn'.ne']

private lemma euler_grid_le {H G : ℝ → ℝ} {a c δ ε : ℝ}
    (hδ : 0 < δ) (hsmall : c * δ ≤ 1)
    (hstep : ∀ s : ℝ, 0 ≤ s →
      H (s+δ) ≤ H s + δ * (a-c*H s+ε))
    (hbase : H 0 ≤ G 0)
    (hsuper : ∀ s : ℝ, 0 ≤ s →
      G s + δ * (a-c*G s+ε) ≤ G (s+δ))
    (n : ℕ) :
    H ((n : ℝ) * δ) ≤ G ((n : ℝ) * δ) := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    have hs : 0 ≤ (n : ℝ) * δ := by positivity
    refine (hstep _ hs).trans (le_trans ?_ (hsuper _ hs))
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hsmall)]

theorem euler_action {m b c : ℝ} {H : ℝ → ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h0 : 0 ≤ H 0)
    (step : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 ≤ s →
      H (s+δ) ≤ H s + δ * (b*m-c*H s+ε)) :
    ∀ t : ℝ, 0 ≤ t → H t ≤ H 0 + actionBound b c t * m := by
  have hbase : H 0 ≤ H 0 + actionBound b c 0 * m := by
    apply le_add_of_nonneg_right
    apply mul_nonneg _ hm
    unfold actionBound
    split
    · simp
    · exact div_nonneg hb hc
  intro t ht
  rcases ht.eq_or_lt with heq | ht'
  · subst t
    exact hbase
  have happrox : ∀ ε : ℝ, 0 < ε →
      H t ≤ H 0 + actionBound b c t * m + t * ε := by
    intro ε hε
    obtain ⟨n, δ, hδ, hn, hsmall, hstep⟩ :=
      action_mesh (c := c) ht' (step ε hε)
    let G : ℝ → ℝ := fun s => H 0 + actionBound b c s * m + s * ε
    have hstart : H 0 ≤ G 0 := by
      simpa only [G, zero_mul, add_zero] using hbase
    have hsuper : ∀ s : ℝ, 0 ≤ s →
        G s + δ * (b*m-c*G s+ε) ≤ G (s+δ) := by
      intro s hs
      by_cases hc0 : c = 0
      · simp only [G, actionBound, if_pos hc0]
        rw [hc0]
        exact le_of_eq (by ring)
      · have hcancel : c * (b / c * m) = b * m := by
          rw [← mul_assoc, mul_comm c, div_mul_cancel₀ _ hc0]
        have hdrop : b * m - c * G s + ε ≤ ε := by
          simp only [G, actionBound, if_neg hc0]
          linarith only [hcancel, mul_nonneg hc (add_nonneg h0 (mul_nonneg hs hε.le))]
        calc
          G s + δ * (b*m-c*G s+ε) ≤ G s + δ * ε :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hdrop hδ.le)
          _ = G (s+δ) := by
            simp only [G, actionBound, if_neg hc0]
            ring
    have hgrid := euler_grid_le (H := H) (G := G) (a := b * m) (ε := ε)
      hδ hsmall hstep hstart hsuper n
    rw [hn] at hgrid
    exact hgrid
  by_contra! hlt
  obtain ⟨ε, hε, hε'⟩ := exists_between (div_pos (sub_pos.mpr hlt) ht')
  have hlt' := (lt_div_iff₀ ht').mp hε'
  linarith only [happrox ε hε, hlt']

end Landau
