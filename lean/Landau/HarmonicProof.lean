-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmSmooth
public import Landau.HarmZero
public import Landau.HarmMul
public import Landau.HarmEuler
public import Landau.HarmLower
public import Landau.HarmRadial
public import Landau.HarmTrace
public import Landau.HarmRing
public import Landau.HarmApprox
public import Landau.HarmRates
public import Landau.HarmPair
public import Landau.HarmGrad
public import Landau.HarmDir
public import Landau.HarmSymm
public import Landau.HarmConst
public import Landau.HarmSquare
public import Landau.HarmIBP
public import Landau.HarmGreen
public import Landau.HarmDualLimit
public import Landau.HarmCenter
public import Landau.GreenProof
public import Landau.Base

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private theorem dir_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    dir (f + a • g) h = dir f h + a * dir g h :=
  dir_linear hf hg hh a (tangent_linear hf hg a)

private theorem plus_pair (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) :
    pair (f + g) h = pair f h + pair g h := by
  simpa using pair_linear hf hg hh 1

private theorem plus_rate (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) :
    dir (f + g) h = dir f h + dir g h := by
  simpa using dir_add hf hg hh 1

private theorem zero_mode (n k : ℕ) : Eigen (n := n) k 0 := by
  refine ⟨contDiff_const, fun g _ => ?_⟩
  rw [show (0 : Field n) = (fun _ => 0) from rfl,(constants 0 g).1,(constants 0 g).2]
  ring

private theorem eigen_linear (hf : Eigen k f) (hg : Eigen k g) (a : ℝ) :
    Eigen k (f + a • g) := by
  refine ⟨hf.1.add (hg.1.const_smul a),?_⟩
  intro h hh
  rw [dir_add hf.1 hg.1 hh, pair_linear hf.1 hg.1 hh, hf.2 h hh, hg.2 h hh]
  ring

private theorem band_zero (n k : ℕ) : Band n k 0 := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih => exact ⟨0,0,ih,zero_mode n _,(add_zero _).symm⟩

private theorem band_smooth (hf : Band n k f) : ContDiff ℝ ∞ f := by
  induction k generalizing f with
  | zero =>
    rw [Band] at hf
    obtain ⟨a,rfl⟩ := hf
    exact contDiff_const
  | succ k ih =>
    rw [Band] at hf
    obtain ⟨p,u,hp,hu,rfl⟩ := hf
    exact (ih hp).add hu.1

private theorem combine (hf : Band n k f) (hg : Band n k g) (a : ℝ) :
    Band n k (f + a • g) := by
  induction k generalizing f g with
  | zero =>
    rw [Band] at hf hg ⊢
    obtain ⟨p,rfl⟩ := hf
    obtain ⟨q,rfl⟩ := hg
    exact ⟨p+a*q,rfl⟩
  | succ k ih =>
    rw [Band] at hf hg ⊢
    obtain ⟨p,u,hp,hu,rfl⟩ := hf
    obtain ⟨q,v,hq,hv,rfl⟩ := hg
    refine ⟨_,_,ih hp hq,eigen_linear hu hv a,?_⟩
    rw [smul_add,add_add_add_comm]

private theorem incl (hf : Band n j f) (hle : j ≤ k) : Band n k f := by
  induction hle with
  | refl => exact hf
  | step h ih =>
    rw [Band]
    exact ⟨f,0,ih,zero_mode _ _,(add_zero _).symm⟩

private theorem solve (hf : Band n k f) (ha : rate n k < a) :
    ∃ u, Band n k u ∧ Solves a f u := by
  induction k generalizing f with
  | zero =>
    rw [Band] at hf
    obtain ⟨c,rfl⟩ := hf
    rw [(rates n).2.1] at ha
    refine ⟨fun _ => c/a,⟨_,rfl⟩,?_⟩
    intro g _
    rw [(constants _ _).1,(constants _ _).2,(constants _ _).2]
    field_simp
    <;> ring
  | succ k ih =>
    rw [Band] at hf
    obtain ⟨p,v,hp,hv,rfl⟩ := hf
    obtain ⟨u,hu,he⟩ := ih hp (((rates n).1 (Nat.lt_succ_self _)).trans ha)
    let c := (a-rate n (k+1))⁻¹
    have hw : Eigen (k+1) (c • v) := by
      simpa using eigen_linear (zero_mode n (k+1)) hv c
    refine ⟨u + c • v,⟨u,_,hu,hw,rfl⟩,?_⟩
    intro g hg
    rw [dir_add (band_smooth hu) hv.1 hg, pair_linear (band_smooth hu) hv.1 hg,
      plus_pair (band_smooth hp) hv.1 hg, he g hg, hv.2 g hg]
    have hne : a - rate n (k+1) ≠ 0 := (sub_pos.mpr ha).ne'
    unfold c
    field_simp
    <;> ring

private theorem solve_mode (hf : ContDiff ℝ ∞ f) (hp : Band n k p)
    (hs : Solves (rate n (k+1)) p f) : Band n (k+1) f := by
  obtain ⟨u,hu,he⟩ := solve hp ((rates n).1 (Nat.lt_succ_self k))
  have hv := band_smooth hu
  rw [Band]
  refine ⟨u, f + (-1:ℝ) • u,hu,⟨hf.add (hv.const_smul (-1:ℝ)),?_⟩,by module⟩
  intro g hg
  rw [dir_add hf hv hg,pair_linear hf hv hg, hs g hg, he g hg]
  ring

end Harmonics

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private theorem green (n : ℕ) : Integrated n := by
  intro p f hp hf
  have hr : ∀ x ∈ shell n, (∀ᶠ t in 𝓝 (p x), (1:ℝ) = 0) ∨
      (ContDiffAt ℝ 2 p x ∧ ContDiffAt ℝ 1 (fun _ : ℝ => (1:ℝ)) (p x)) := by
    intro x _
    exact Or.inr ⟨(hp.of_le (by simp)).contDiffAt,contDiffAt_const⟩
  obtain ⟨X,D,hX,hD,hi,hform⟩ := round_green n p (fun _ => 1) hp.continuous hr
  have hA : dir p f = ∫ x, contraction X x (sphereGrad f x) ∂πN n := by
    apply integral_congr_ae
    filter_upwards [gas_shell n] with x hx
    rw [contraction,(hform x hx).1,one_smul]
    rfl
  rw [hA,integrate_linear hX hD hi hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [gas_shell n] with x hx
  have h := (hform x hx).2 _ (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  rw [h,deriv_const]
  simp

private theorem hom_band (hf : Hom n k f) : Band n k f := by
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    cases k with
    | zero =>
      rw [Band]
      exact degree_zero hf rfl
    | succ k =>
      let e := (EuclideanSpace.basisFun (Fin 3) ℝ)
      let p := fun x => centeredTrace f x e
      have hh : Hom n (k-1) p :=
        trace_lower hf (fun h z => (lower smooth h z).1) e
      have hband : Band n k p := incl (ih _ (by omega : k-1 < k+1) hh) (by omega)
      apply solve_mode (smooth hf) hband
      apply lap_formula (green n) (smooth hf) (smooth hh)
      intro x _
      have h₁ := euler smooth hf x
      have h₂ := radial_second x h₁ (euler smooth (lower smooth hf x).1 x)
      have hrad : ∑ i, inner ℝ (x i) (grad f x i) = ((k+1:ℕ):ℝ) * f x := by
        rw [← h₁, gradient_pair]
        exact Finset.sum_congr rfl fun i _ => real_inner_comm ..
      change roundLap f x e = centeredTrace f x e - rate n (k+1) * f x
      rw [roundLap,h₂,hrad,rate]
      have hn := count_pos n
      field_simp
      <;> ring

private theorem finite_band (hf : Poly n f) : ∃ k, Band n k f := by
  induction hf with
  | term h => exact ⟨_,hom_band h⟩
  | add _ _ ih ig =>
    obtain ⟨i,h1⟩ := ih
    obtain ⟨j,h2⟩ := ig
    refine ⟨max i j,?_⟩
    simpa using combine (incl h1 (le_max_left i j)) (incl h2 (le_max_right i j)) 1

end Harmonics

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private theorem centered (hu : Eigen (k+1) u) : (∫ x, u x ∂πN n) = 0 := by
  have he := hu.2 (fun _ => 1) contDiff_const
  rw [(symmetric _ _).2,(constants _ u).1,(symmetric u _).1,(constants _ u).2,one_mul] at he
  have hr := (rates n).1 (Nat.zero_lt_succ k)
  rw [(rates n).2.1] at hr
  exact (mul_eq_zero.mp he.symm).resolve_left hr.ne'

private theorem orthogonal (hu : Eigen (k+1) u) (hp : Band n j p) (hle : j ≤ k) :
    pair u p = 0 := by
  induction j generalizing p with
  | zero =>
    rw [Band] at hp
    obtain ⟨a,rfl⟩ := hp
    rw [(symmetric _ _).1,(constants _ u).2,centered hu,mul_zero]
  | succ j ih =>
    rw [Band] at hp
    obtain ⟨f,v,hf,hv,rfl⟩ := hp
    have he := hu.2 v hv.1
    rw [(symmetric u v).2,hv.2 u hu.1,(symmetric v u).1] at he
    have hne : rate n (j+1) ≠ rate n (k+1) := ((rates n).1 (by omega : j+1 < k+1)).ne
    have hz : pair u v = 0 := by
      by_contra h
      exact hne (mul_right_cancel₀ h he)
    rw [(symmetric u _).1,plus_pair (band_smooth hf) hv.1 hu.1,(symmetric f u).1,
      (symmetric v u).1,hz,ih hf (by omega),add_zero]

private theorem plane_bound (hr : 0 < a) {b F U P X Y : ℝ} (hb : a ≤ b) (hu : 0 ≤ U)
    (h : a * (2*X-P) ≤ F + (-a/b) * (b*Y) + (-a/b) * (b*Y + (-a/b)*(b*U))) :
    a * (2*(X+Y)-(P+U)) ≤ F := by
  have hb' : 0 < b := hr.trans_le hb
  have hp : a^2/b * U ≤ a * U := by
    apply mul_le_mul_of_nonneg_right _ hu
    rw [div_le_iff₀ hb',sq]
    exact mul_le_mul_of_nonneg_left hb hr.le
  rw [show F + (-a/b) * (b*Y) + (-a/b) * (b*Y + (-a/b)*(b*U)) =
    F - 2*a*Y + a^2/b * U by field_simp; ring] at h
  linarith

private theorem dual (hf : ContDiff ℝ ∞ f) (hm : (∫ x, f x ∂πN n) = 0) (hp : Band n k p) :
    rate n 1 * (2 * pair f p - pair p p) ≤ dir f f := by
  letI := gas_probability n
  have hnn (v : Field n) : 0 ≤ pair v v := integral_nonneg fun _ => mul_self_nonneg _
  have hr := (rates n).2.2.1
  induction k generalizing p f with
  | zero =>
    rw [Band] at hp
    obtain ⟨a,rfl⟩ := hp
    rw [(symmetric f _).1,(constants a f).2,hm,mul_zero,mul_zero,zero_sub]
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le (neg_nonpos.mpr (hnn _))).trans (dir_square hf).1
  | succ k ih =>
    rw [Band] at hp
    obtain ⟨p,u,hp,hu,rfl⟩ := hp
    let c := - rate n 1 / rate n (k+1)
    have ht := band_smooth hp
    have hz := orthogonal hu hp le_rfl
    have hg : ContDiff ℝ ∞ (f + c • u) := hf.add (hu.1.const_smul c)
    have m : (∫ x, (f + c • u) x ∂πN n) = 0 := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [integral_add ((shell_bounded hf.continuous 1).integrable le_rfl)
        (((shell_bounded hu.1.continuous 1).integrable le_rfl).const_mul c),
        integral_const_mul,hm,centered hu,mul_zero,add_zero]
    have hh := ih hg m hp
    rw [pair_linear hf hu.1 ht,hz,mul_zero,add_zero,dir_add hf hu.1 hg,
      (symmetric f (f + c • u)).2, dir_add hf hu.1 hf, hu.2 f hf,hu.2 _ hg,
      (symmetric u (f + c • u)).1,pair_linear hf hu.1 hu.1,(symmetric u f).1] at hh
    have hq : pair f (p+u) = pair f p + pair f u := by
      rw [(symmetric f _).1,plus_pair ht hu.1 hf,(symmetric p f).1,(symmetric u f).1]
    have hv : pair (p+u) (p+u) = pair p p + pair u u := by
      rw [plus_pair (h := p+u) ht hu.1 (ht.add hu.1),(symmetric p _).1,(symmetric u (p+u)).1,
        plus_pair ht hu.1 ht,plus_pair ht hu.1 hu.1,(symmetric p u).1,hz,zero_add,add_zero]
    rw [hq,hv]
    apply plane_bound hr ((rates n).1.monotone (by omega : 1 ≤ k+1)) (hnn u)
    rw [mul_add (rate n (k+1)) (pair f u),mul_left_comm (rate n (k+1)) c] at hh
    exact hh

end Harmonics

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private theorem positive (n : ℕ) : Positive n := by
  intro f hf hm
  have hs : ∀ {p : Field n}, Poly n p → ContDiff ℝ ∞ p := by
    intro p hp
    obtain ⟨k,hk⟩ := finite_band hp
    exact band_smooth hk
  refine from_polynomials hf ?_ (rates n).2.2.1
  intro ε he
  obtain ⟨p,hp,hgood⟩ := approximate (poly_mul multiply) hs hf.continuous he
  obtain ⟨k,hk⟩ := finite_band hp
  exact ⟨p,hs hp,hgood,dual hf hm hk⟩

/-- Sharp Poincaré inequality on the energy and momentum sphere. -/
theorem poincare : RoundPoincare := by
  intro n _ f hf
  exact remove_mean (positive n) (rates n).2.2.1 (rates n).2.2.2 hf (dir_square hf).2

end Harmonics

end Landau
