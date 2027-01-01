-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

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

theorem kernel_replace (r : Frame A m) (hf : Profile R δ a f)
    {D : ℝ} {i : ↥A} {t : Data A → ℝ} (ht : admissibleTest R δ a D i t)
    (y : Data A)
    (hupdate : ∀ v, joint f (Function.update y i v) = f v ^ 2 * without f i y ∧
      without f i (Function.update y i v) = without f i y)
    (hint : Integrable (fun v => t (Function.update y i v)) volume)
    (hi : Integrable (fun v => kernelTest m f i t (Function.update y i v)) volume)
    (hj : Integrable (fun v => weightedData m f (Function.update y i v)) volume)
    (hcore : MeasurableSet (innerBox R δ a))
    (hvol : 0 < a*δ^3) (hm : volume.real (innerBox R δ a) = a*δ^3)
    (hdom : ∀ v ∈ slab R δ a, ∀ w ∈ innerBox R δ a,
      without f i y ≠ 0 → reference m (Function.update y i v) ≤
        exp 100 * reference m (Function.update y i w)) (hd : 0 ≤ D) :
    (∫ v, kernelTest m f i t (Function.update y i v)) ≤
      exp 100 * D / (a*δ^3) * (∫ v, weightedData m f (Function.update y i v)) := by
  obtain ⟨C, hC⟩ := ht.2.1
  have hwithout : 0 ≤ without f i y := by
    unfold without
    exact Finset.prod_nonneg fun j _ => sq_nonneg _
  have hweight (w : V) : 0 ≤ weightedData m f (Function.update y i w) := by
    unfold weightedData
    rw [(hupdate w).1]
    exact mul_nonneg (reference_nonneg _ _) (mul_nonneg (sq_nonneg _) hwithout)
  have hpoint (w : V) (hw : w ∈ innerBox R δ a) (v : V) :
      kernelTest m f i t (Function.update y i v) ≤
        exp 100 * weightedData m f (Function.update y i w) *
          t (Function.update y i v) := by
    by_cases hv : v ∈ slab R δ a
    · unfold kernelTest weightedData
      rw [(hupdate v).2, (hupdate w).1, hf.core w hw, one_pow, one_mul,
        ← mul_assoc (exp 100) (reference m (Function.update y i w)) (without f i y)]
      by_cases hz : without f i y = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hdom v hv w hw hz) hwithout)
        (hC (Function.update y i v)).1
    · have hz : t (Function.update y i v) = 0 :=
        ht.2.2.1 (Function.update y i v) (by
          simpa only [Function.update_self] using hv)
      simp [kernelTest, hz]
  let K : ℝ := ∫ v, kernelTest m f i t (Function.update y i v)
  have hbound (w : V) (hw : w ∈ innerBox R δ a) :
      K ≤ exp 100 * D * weightedData m f (Function.update y i w) := by
    calc
      K ≤ ∫ v, exp 100 * weightedData m f (Function.update y i w) *
            t (Function.update y i v) :=
        integral_mono hi
          (hint.const_mul (exp 100 * weightedData m f (Function.update y i w)))
          (hpoint w hw)
      _ = exp 100 * weightedData m f (Function.update y i w) *
            (∫ v, t (Function.update y i v)) := by
        rw [integral_const_mul]
      _ ≤ exp 100 * weightedData m f (Function.update y i w) * D :=
        mul_le_mul_of_nonneg_left (ht.2.2.2 y)
          (mul_nonneg (exp_pos _).le (hweight w))
      _ = exp 100 * D * weightedData m f (Function.update y i w) := by ring
  have hfinite : volume (innerBox R δ a) ≠ ⊤ := by
    intro htop
    change (volume (innerBox R δ a)).toReal = a * δ ^ 3 at hm
    rw [htop, ENNReal.toReal_top] at hm
    exact hvol.ne hm
  have hc : IntegrableOn (fun _ : V => K) (innerBox R δ a) volume :=
    integrableOn_const hfinite
  have hmul : a * δ ^ 3 * K ≤
      exp 100 * D * (∫ v, weightedData m f (Function.update y i v)) := by
    calc
      a * δ ^ 3 * K = ∫ _w in innerBox R δ a, K := by
        rw [setIntegral_const, smul_eq_mul, hm]
      _ = ∫ w, (innerBox R δ a).indicator (fun _ : V => K) w := by
        rw [integral_indicator hcore]
      _ ≤ ∫ w, exp 100 * D * weightedData m f (Function.update y i w) := by
        refine integral_mono ((integrable_indicator_iff hcore).2 hc)
          (hj.const_mul (exp 100 * D)) ?_
        intro w
        by_cases hw : w ∈ innerBox R δ a
        · rw [Set.indicator_of_mem hw]
          exact hbound w hw
        · rw [Set.indicator_of_notMem hw]
          exact mul_nonneg (mul_nonneg (exp_pos _).le hd) (hweight w)
      _ = exp 100 * D * (∫ v, weightedData m f (Function.update y i v)) := by
        rw [integral_const_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ hvol, mul_comm _ (a * δ ^ 3)]
  exact hmul

end Cluster

end Landau
