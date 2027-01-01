-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TraceBound
public import Landau.TraceDifferential
public import Landau.TraceOperator

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2

variable {n : ℕ}

def LocalTrace (u : Field n) (G : Gas n → Gas n) (z : Parameters) : Prop :=
  MemLp (fun x => (u (affineTest z x), G (affineTest z x))) 2 (πN n) ∧
  ∃ v : ℕ → Field n, (∀ k, ContDiff ℝ ∞ (v k)) ∧
    Tendsto (fun k => eLpNorm (fun x =>
      jetAt (v k) (affineTest z x) - (u (affineTest z x), G (affineTest z x))) 2 (πN n))
      atTop (𝓝 0)

private theorem trace_sub (c t : ℝ) (Y : Fin 3 → Gas n → Gas n)
    (x : Gas n) (p q : Jet n) :
    traceVector c t Y x (p-q) = traceVector c t Y x p - traceVector c t Y x q := by
  ext k
  simp [traceVector, inner_sub_left, Finset.sum_sub_distrib, mul_sub]

theorem close_trace {u : Field n} {G : Gas n → Gas n} {z : Parameters}
    (h : LocalTrace u G z) (Y : Directions n)
    (hY : ∀ i j k, ContDiff ℝ ∞ (Y i j k)) (c : ℝ) :
    closedD Y (fun x => c * u (affineTest z x))
      (fun i j x => traceVector c (√z.2) (Y i j) x
        (u (affineTest z x), G (affineTest z x))) := by
  obtain ⟨ha,v,hv,hb⟩ := h
  let A : Gas n → Jet n := fun x => (u (affineTest z x), G (affineTest z x))
  let B : ℕ → Gas n → Jet n := fun k x => jetAt (v k) (affineTest z x)
  have ht : Tendsto (fun k => eLpNorm (B k - A) 2 (πN n)) atTop (𝓝 0) := hb
  have h0 := transport (A := A) (B := B) (T := fun _ p => c*p.1) ha ht
    (by fun_prop) (fun _ _ _ => mul_sub _ _ _) (by
      refine ⟨‖c‖,norm_nonneg _,Eventually.of_forall fun x p => ?_⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hV (i j : Idx n) := transport (A := A) (B := B)
    (T := traceVector c (√z.2) (Y i j)) ha ht
    (continuous_traceVector c _ _ (fun k => (hY i j k).continuous))
    (trace_sub _ _ _) (by
      obtain ⟨C,hC,hbound⟩ := trace_bound c (√z.2) (Y i j) (fun k => (hY i j k).continuous)
      refine ⟨C,hC,?_⟩
      filter_upwards [gas_shell n] with x hx
      exact hbound x hx)
  refine ⟨h0.1,fun i j => (hV i j).1,
    fun k x => c * v k (affineTest z x), ?_,h0.2,?_⟩
  · intro k
    apply contDiff_const.mul
    apply (hv k).comp
    unfold affineTest affine
    fun_prop
  · intro i j
    apply (hV i j).2.congr'
    refine Eventually.of_forall fun k => ?_
    have hd : tripleD Y (fun x => c * v k (affineTest z x)) i j =
        fun x => traceVector c (√z.2) (Y i j) x (B k x) :=
      funext (differential (hv k) z c Y i j)
    dsimp only
    rw [hd]

end TraceL2

end Landau
