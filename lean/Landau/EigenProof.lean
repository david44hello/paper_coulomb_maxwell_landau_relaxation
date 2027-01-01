-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigOperator
public import Landau.EigBasis
public import Landau.EigExpand
public import Landau.EigNorm
public import Landau.EigTrace
public import Landau.EigMax
public import Landau.EigCoords
public import Landau.EigSup
public import Landau.EigDet
public import Landau.EigVector
public import Landau.EigGraph
public import Landau.EigSchur
public import Landau.EigAt
public import Landau.EigScalar
public import Landau.EigCross
public import Landau.EigCongr
public import Landau.EigJoint
public import Landau.EigFirst
public import Landau.EigTerm
public import Landau.EigFractions

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

private theorem diagonal (hm : SymmetricFamily M) (sp : Spectral M x e d) (v : V) :
    M x v v = ∑ i, d i * inner ℝ (e i) v ^ 2 := by
  rw [expand hm e x v v]
  apply Finset.sum_congr rfl
  intro i _
  rw [sp.2]
  ring

private theorem first (hm : SymmetricFamily M) (sp : Spectral M x e d) :
    largest M x = d 0 :=
  maximum sp.1 (squares e) (diagonal hm sp) ((coordinates sp).1 0)

private theorem spectral (hm : SymmetricFamily M) (x : Gas n) :
    ∃ e d, Spectral M x e d := by
  obtain ⟨T,hT,h⟩ := operator hm x
  exact basis hT h

private theorem eigenvector (hm : SymmetricFamily M) (x : Gas n) :
    ∃ v : V, ‖v‖ = 1 ∧ ∀ w, M x v w = largest M x * inner ℝ v w := by
  obtain ⟨e,d,sp⟩ := spectral hm x
  refine ⟨e 0,e.orthonormal.1 _,?_⟩
  rw [first hm sp]
  exact sp.2 0

private theorem char_eq (hm : SymmetricFamily M) (e : Frame3) :
    CharIdentity (entry M e 0 0) (entry M e 1 1) (entry M e 2 2)
      (entry M e 0 1) (entry M e 0 2) (entry M e 1 2) (largest M) := by
  intro x
  obtain ⟨v,hv,h⟩ := eigenvector hm x
  have he i := (expand hm e x v (e i)).symm.trans (h (e i))
  simp only [Fin.sum_univ_three] at he
  unfold minor entry
  apply determinant _ _ _ _ _ _ _ _ _ (nonzero e hv (squares e v))
  · have h0 := he 0
    rw [hm.2.1 x (e 1) (e 0),hm.2.1 x (e 2) (e 0),real_inner_comm (e 0) v] at h0
    linear_combination -h0
  · have h1 := he 1
    rw [hm.2.1 x (e 2) (e 1),real_inner_comm (e 1) v] at h1
    linear_combination -h1
  · have h2 := he 2
    rw [real_inner_comm (e 2) v] at h2
    linear_combination -h2

private theorem principal (hm : SymmetricFamily M) (sp : Spectral M x e d)
    (gap : trace3 M x < 2 * largest M x) :
    0 ≤ d 2 ∧ d 2 ≤ d 1 ∧ d 1 < d 0 := by
  have hn := hm.2.2.1 x (e 2)
  rw [(coordinates sp).1] at hn
  rw [trace e d (diagonal hm sp),first hm sp] at gap
  exact ⟨hn,sp.1 (by decide : (1 : Fin 3) ≤ 2),by linarith⟩

private theorem max_cont (hm : SymmetricFamily M) : Continuous (largest M) := by
  obtain ⟨e,_,_⟩ := spectral hm 0
  exact sup_continuous (F := fun x v => M x v v) (joint hm e (expand hm e))

end Variation

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

private theorem schur_slope (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hc : ContDiff ℝ 2 c) (hr : ContDiff ℝ 2 r) (hs : ContDiff ℝ 2 s)
    (hh : ContDiff ℝ 2 h) (hL : Continuous L) (hp : CharIdentity a b c r s h L)
    (h0 : a x = L x) (h1 : b x < L x) (h2 : c x < L x)
    (hr0 : r x = 0) (hs0 : s x = 0) (hh0 : h x = 0) :
    ContDiffAt ℝ 2 L x ∧
    (∀ z, fderiv ℝ L x z = fderiv ℝ a x z) ∧
    ∀ z, secondAlong L x z = secondAlong a x z +
      2 * ((fderiv ℝ r x z)^2 / (L x-b x) + (fderiv ℝ s x z)^2 / (L x-c x)) := by
  have hm : minor b c h x (L x) ≠ 0 := by
    unfold minor
    rw [hh0,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)).ne'
  have graph := schur_graph hp hL hb.continuous hc.continuous hh.continuous hm
  have hl : ContDiffAt ℝ 2 L x := by
    apply implicit_regular hL (schur_regular ha hb hc hr hs hh _ hm) _ graph
    intro t
    simp [schur,h0,hr0,hs0]
  let U y := (L y - c y) / minor b c h y (L y)
  let W y := (L y - b y) / minor b c h y (L y)
  let J y := (2 * h y) / minor b c h y (L y)
  have hd : ContDiffAt ℝ 2 (fun y => minor b c h y (L y)) x :=
    ((hl.sub hb.contDiffAt).mul (hl.sub hc.contDiffAt)).sub (hh.contDiffAt.pow 2)
  have hu : ContDiffAt ℝ 2 U x := (hl.sub hc.contDiffAt).div hd hm
  have hw : ContDiffAt ℝ 2 W x := (hl.sub hb.contDiffAt).div hd hm
  have hj : ContDiffAt ℝ 2 J x := (contDiffAt_const.mul hh.contDiffAt).div hd hm
  have he : L =ᶠ[𝓝 x] fun y => a y + r y * r y * U y + s y * s y * W y +
      r y * s y * J y := graph.mono fun _ ht => sub_eq_zero.mp ht
  refine ⟨hl,?_,?_⟩
  · intro z
    rw [he.fderiv_eq]
    exact first_sum ha.contDiffAt hr.contDiffAt hs.contDiffAt hu hw hj hr0 hs0 z
  · intro z
    have hu' := (hr.contDiffAt.mul hr.contDiffAt).mul hu
    have hw' := (hs.contDiffAt.mul hs.contDiffAt).mul hw
    have hj' := (hr.contDiffAt.mul hs.contDiffAt).mul hj
    have prod (u v : Field n) := @second_mul n x u v
    rw [second_congr he, second_add ((ha.contDiffAt.add hu').add hw') hj',
      second_add (ha.contDiffAt.add hu') hw', second_add ha.contDiffAt hu',
      second_term prod hr.contDiffAt hr.contDiffAt hu hr0 hr0,
      second_term prod hs.contDiffAt hs.contDiffAt hw hs0 hs0,
      second_term prod hr.contDiffAt hs.contDiffAt hj hr0 hs0]
    simp only [U,W,J,minor,hh0,add_assoc]
    exact congrArg (secondAlong a x z + ·) (by
      simpa only [add_assoc] using simplify_terms h1 h2 (fderiv ℝ r x z) (fderiv ℝ s x z))

end Variation

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

/-- First and second variations at a simple maximum separated by the trace bound.
The two remaining eigenvalues need no separation from one another. -/
theorem hadamard : Hadamard := by
  intro n M hm
  refine ⟨max_cont hm, ?_⟩
  intro x gap
  obtain ⟨e,d,sp⟩ := spectral hm x
  obtain ⟨hd,ho⟩ := coordinates sp
  obtain ⟨hn,hb,hg⟩ := principal hm sp gap
  have entry_smooth (i j : Fin 3) : ContDiff ℝ 2 (entry M e i j) := hm.1 _ _
  have htop := first hm sp
  obtain ⟨hc,hf,hs⟩ := schur_slope (entry_smooth 0 0) (entry_smooth 1 1)
    (entry_smooth 2 2) (entry_smooth 0 1) (entry_smooth 0 2) (entry_smooth 1 2)
    (max_cont hm) (char_eq hm e) ((hd 0).trans htop.symm)
    (by rw [entry,hd,htop]; exact hg) (by rw [entry,hd,htop]; exact hb.trans_lt hg)
    (ho 0 1 (by decide)) (ho 0 2 (by decide)) (ho 1 2 (by decide))
  refine ⟨hc,e,d 0,d 1,d 2,e.orthonormal,htop.symm,⟨hn,hb,hg⟩,
    (trace e d (diagonal hm sp)).symm,hd 0,hd 1,hd 2,ho,?_,hf,?_⟩
  · intro w
    rw [diagonal hm sp,Fin.sum_univ_three]
  · intro z
    specialize hs z
    simp only [entry,htop,hd] at hs
    exact hs

end Variation

end Landau
