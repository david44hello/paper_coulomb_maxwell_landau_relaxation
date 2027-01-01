-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NormalDensity
public import Landau.FluxMeas

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma graph_inner_eq {n : ℕ} {a b : Field n}
    (ha : MemLp a 2 (πN n)) (hb : MemLp b 2 (πN n)) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x ∂πN n := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  rw [hx, hy] <;> first | rfl | exact mul_comm _ _

private lemma graph_pair_tendsto {n : ℕ} {u : ℕ → Field n} {f v : Field n}
    (hu : ∀ m, MemLp (u m) 2 (πN n))
    (hf : MemLp f 2 (πN n)) (hv : MemLp v 2 (πN n))
    (hlim : Tendsto (fun m => eLpNorm (u m - f) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, u m x * v x ∂πN n) atTop
      (𝓝 (∫ x, f x * v x ∂πN n)) := by
  have hnorm (m : ℕ) :
      ‖(hu m).toLp (u m) - hf.toLp f‖ =
        (eLpNorm (u m - f) 2 (πN n)).toReal := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
  have ht : Tendsto (fun m => (hu m).toLp (u m)) atTop
      (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [hnorm]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hi : Tendsto
      (fun m => inner ℝ ((hu m).toLp (u m)) (hv.toLp v)) atTop
      (𝓝 (inner ℝ (hf.toLp f) (hv.toLp v))) :=
    ht.inner tendsto_const_nhds
  simpa only [graph_inner_eq] using hi

private lemma graph_coord_le (z : V) (k : Fin 3) :
    ‖z k‖ ≤ ‖z‖ := by
  exact PiLp.norm_apply_le z k

private lemma graph_coord_cont (k : Fin 3) :
    Continuous (fun z : V => z k) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact graph_coord_le (x - y) k

private lemma graph_coord_memLp {n : ℕ} {G : Gas n → V}
    (hG : MemLp G 2 (πN n)) (k : Fin 3) :
    MemLp (fun x => G x k) 2 (πN n) := by
  refine hG.mono
    ((graph_coord_cont k).comp_aestronglyMeasurable hG.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => graph_coord_le (G x) k

private lemma graph_coord_tendsto {n : ℕ}
    {U : ℕ → Gas n → V} {G : Gas n → V}
    (hlim : Tendsto (fun m => eLpNorm (U m - G) 2 (πN n)) atTop (𝓝 0))
    (k : Fin 3) :
    Tendsto (fun m => eLpNorm
      ((fun x => U m x k) - (fun x => G x k)) 2 (πN n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro m
  by_cases hm : AEStronglyMeasurable (U m - G) (πN n)
  · have hc : AEStronglyMeasurable
        ((fun x => U m x k) - (fun x => G x k)) (πN n) :=
      (graph_coord_cont k).comp_aestronglyMeasurable hm
    have hle : ∀ x, ‖U m x k - G x k‖ ≤ ‖U m x - G x‖ :=
      fun x => graph_coord_le (U m x - G x) k
    apply eLpNorm_mono <;>
      first
      | exact hc
      | exact hm
      | exact hle
      | exact Eventually.of_forall hle
  · simp [eLpNorm, hm]

theorem graph_unique {n : ℕ}
    (ibp : ∀ (u v : Field n), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      ∀ (i j : Idx n) (k : Fin 3),
      (∫ x, rotation u i j x k * v x ∂πN n) =
        -(∫ x, u x * rotation v i j x k ∂πN n))
    (separate : ∀ f : Field n, MemLp f 2 (πN n) →
      (∀ v : Field n, ContDiff ℝ ∞ v → (∫ x, f x * v x ∂πN n) = 0) →
        f =ᵐ[πN n] 0)
    {f : Field n} {g g' : Flux n} (hg : InGraph f g) (hg' : InGraph f g') :
    ∀ i j, g i j =ᵐ[πN n] g' i j := by
  intro i j
  have hweak (G : Flux n) (hG : InGraph f G) (k : Fin 3)
      (v : Field n) (hv : ContDiff ℝ ∞ v) :
      (∫ x, G i j x k * v x ∂πN n) =
        -(∫ x, f x * rotation v i j x k ∂πN n) := by
    obtain ⟨hf, hG₂, u, hu, hu₀, hu₁⟩ := hG
    have hleft := graph_pair_tendsto
      (u := fun m x => rotation (u m) i j x k)
      (f := fun x => G i j x k) (v := v)
      (fun m => graph_coord_memLp
        (shell_bounded (rotation_cont (hu m) i j) 2) k)
      (graph_coord_memLp (hG₂ i j) k)
      (shell_bounded hv.continuous 2)
      (graph_coord_tendsto
        (U := fun m => rotation (u m) i j) (G := G i j) (hu₁ i j) k)
    have hright := graph_pair_tendsto
      (u := u) (f := f) (v := fun x => rotation v i j x k)
      (fun m => shell_bounded (hu m).continuous 2)
      hf
      (graph_coord_memLp (shell_bounded (rotation_cont hv i j) 2) k)
      hu₀
    apply tendsto_nhds_unique hleft
    refine hright.neg.congr' ?_
    exact Eventually.of_forall fun m => (ibp (u m) v (hu m) hv i j k).symm
  have heq (k : Fin 3) :
      ∀ᵐ x ∂πN n, g i j x k = g' i j x k := by
    let a : Field n := fun x => g i j x k
    let b : Field n := fun x => g' i j x k
    have ha : MemLp a 2 (πN n) := graph_coord_memLp (hg.2.1 i j) k
    have hb : MemLp b 2 (πN n) := graph_coord_memLp (hg'.2.1 i j) k
    have hz : a - b =ᵐ[πN n] 0 := by
      refine separate (a - b) (ha.sub hb) ?_
      intro v hv
      have hv₂ := shell_bounded hv.continuous 2
      rw [← graph_inner_eq (ha.sub hb) hv₂, MemLp.toLp_sub,
        inner_sub_left, graph_inner_eq ha hv₂, graph_inner_eq hb hv₂]
      exact sub_eq_zero.mpr
        ((hweak g hg k v hv).trans (hweak g' hg' k v hv).symm)
      all_goals assumption
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp (show a x - b x = 0 from hx)
  have hall : ∀ᵐ x ∂πN n, ∀ k : Fin 3, g i j x k = g' i j x k :=
    ae_all_iff.mpr heq
  filter_upwards [hall] with x hx
  ext k
  exact hx k

end Landau
