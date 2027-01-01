-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftPath
public import Landau.SoftOptimized
public import Landau.SoftShiftTransfer
public import Landau.ShiftProfile

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {G : ℝ → ℝ → ℝ}

theorem propagate (theory : MarkovTheory) (sem : SemigroupResult γ) (hg : γ ≤ 0)
    (hk : 2 ≤ k) (step : stepLaw γ k G)
    (hG : ∀ T, 0 < T → ContinuousOn (G T) (Ici 0)) (hz : ∀ H : ℝ, 0 ≤ H → 0 ≤ G 0 H)
    (hn : 2 ≤ n) {F : Path n} (he : evolves γ F) (hd : Good (F 0))
    {T : ℝ} (ht : 0 ≤ T) :
    shifted (F T) k ≤ 2 * shifted (F 0) k + G T (h (πN n) (F 0)) := by
  letI := gas_probability n
  obtain ⟨φ,hφ,hder,hpow,hdata⟩ := shifted_profiles (by linarith : 1 < k)
  obtain ⟨h0,hb,_⟩ := hdata n (F 0) hd
  have ht' := (hdata n (F T) (sem.1.symm (by omega) F he hd T ht)).1
  rcases ht.eq_or_lt with ht0 | htpos
  · subst T
    have hpos : 0 ≤ shifted (F 0) k := by
      apply integral_nonneg_of_ae
      filter_upwards [hd.1.nonneg] with x hx
      exact mul_nonneg (by positivity) hx
    have hh : 0 ≤ h (πN n) (F 0) := div_nonneg (H_nonneg hd.1) (count_pos n).le
    linarith only [hpos,hz _ hh]
  obtain ⟨S,hs,hS⟩ := he
  rw [← ht',← h0,hS T ht]
  apply lift_moment S hs _ hb T ht hd.1 hd.2.2 _ (hG T htpos)
  intro f hf hh hm
  exact path_estimate theory sem hg step n hn S hs φ ⟨hφ,hder,hpow⟩ f hf hh hm T htpos

theorem linear_moment (theory : MarkovTheory) (sem : SemigroupResult (-2-α))
    (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) (hl : k ≤ kLinear α) :
    VerySoftMoment (-2-α) k := by
  obtain ⟨C,hC,hstep⟩ := linear_step ha ha' hk hl
  refine ⟨C,hC,?_⟩
  intro n hn F he hf T ht
  exact propagate theory sem (by linarith) hk hstep (fun _ _ => by fun_prop)
    (fun _ _ => by simp) hn he hf ht

theorem critical_moment (theory : MarkovTheory) (sem : SemigroupResult (-2-α))
    (ha : 0 < α) (ha' : α ≤ 1) (hk : kLinear α < k) (hl : k ≤ kStar α) :
    CriticalMoment α k := by
  obtain ⟨C,hC,hstep⟩ := critical_step ha ha' hk hl
  have hk' := (critical_indices ha ha' hk hl).1
  have hx : 0 < α*(k-1)/4 := div_pos (mul_pos ha (by linarith)) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n hn F he hf T ht
  refine propagate theory sem (by linarith) hk' hstep ?_ ?_ hn he hf ht
  · intro t _
    exact (continuous_const.mul (continuous_const.add
      ((continuous_id.rpow_const (fun _ => Or.inr hx.le)).mul continuous_const))).continuousOn
  · intro H hH
    positivity

end Soft

end Landau
