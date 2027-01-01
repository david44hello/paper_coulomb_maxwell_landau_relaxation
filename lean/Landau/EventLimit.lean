-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowGood
public import Landau.WindowLower
public import Landau.WindowTypical
public import Landau.WindowScarce
public import Landau.WindowLipschitz
public import Landau.WindowLimit
public import Landau.WindowCharge

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- A bounded Lipschitz entropy test detects an event of probability tending
to one for the physical product and exponentially small reference area. -/
theorem event_sequence (kl : VariationalKL) (ll : SampleLLN) (nc : NormalCoordinates)
    {f : V → ℝ} (hf : Normalized f) {L r : ℝ}
    (hL : 48 ≤ L) (ht : nlTail f (L/6) < 1/4) (hr : r < relativeH f) :
    ∃ (δ : ℝ) (A : ∀ n, Set (Gas n)), δ ∈ Ioc (0:ℝ) (1/4) ∧
      (∀ n, MeasurableSet (A n) ∧ ∀ x ∈ A n, x ∉ bad n L) ∧
      (∀ᶠ n in atTop, scarce (A n) r) ∧
      Tendsto (fun n => (sampleLaw n f).real (eventAt n δ (A n))) atTop (𝓝 1) := by
  obtain ⟨a,K,hK,hb,ha,he,hmean⟩ := kl f hf r hr
  obtain ⟨hm,hi,hei⟩ := test_continuous hK hb ha hf
  let δ := min (1/4) (((∫ v, a v ∂lawV f) - r)/(12*K))
  have hd : δ ∈ Ioc (0:ℝ) (1/4) :=
    ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr hmean) (by positivity)),min_le_left _ _⟩
  let s := r+3*K*δ
  have hsm : s+3*K*δ < ∫ v, a v ∂lawV f := by
    have h := (le_div_iff₀ (by positivity : 0 < 12*K)).mp
      (min_le_right (1/4) (((∫ v, a v ∂lawV f) - r)/(12*K)))
    change δ * (12*K) ≤ _ at h
    unfold s
    linarith only [h,hmean]
  refine ⟨δ,(fun n => goodTest n a s L),hd,?_,?_,?_⟩
  · intro n
    exact ⟨(window_meas hm s L δ).2.2.1,fun _ h => h.2⟩
  · filter_upwards [window_typical ll hd.1] with n hn
    exact window_scarce nc hK ha hm hd.2 le_rfl hn (window_exp hm hei he n r)
  · exact window_lower ll hf hK ha hi hd hL ht hsm
      (fun h1 h2 h3 => empirical_good hK ha hd.2 hL h1 h2 h3)

/-- It suffices to estimate the probability of each such event on the
typical window. There is no density of sample statistics in this limit. -/
theorem event_limit (kl : VariationalKL) (ll : SampleLLN) (nc : NormalCoordinates)
    {f : V → ℝ} (hf : Normalized f) {L b : ℝ} (hb : 0 ≤ b)
    (hL : 48 ≤ L) (ht : nlTail f (L/6) < 1/4)
    (bound : ∀ n, 4 ≤ n → ∀ δ ∈ Ioc (0:ℝ) (1/4), ∀ A : Set (Gas n),
      MeasurableSet A → (∀ x ∈ A, x ∉ bad n L) → ∀ r : ℝ, 0 < r → scarce A r →
      r * (sampleLaw n f).real (eventAt n δ A) ≤ b + 3/Count n) :
    relativeH f ≤ b := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨δ,A,hd,hA,hsmall,hprob⟩ := event_sequence kl ll nc hf hL ht hr'
  refine hr.not_ge (probability_lower hprob ?_)
  filter_upwards [eventually_ge_atTop (4:ℕ),hsmall] with n hn hs
  exact bound n hn δ hd (A n) (hA n).1 (hA n).2 r (hb.trans_lt hr) hs

end Landau
