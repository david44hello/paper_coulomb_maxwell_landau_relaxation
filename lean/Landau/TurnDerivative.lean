-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Turn

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem turn_zero {n : ℕ} (i j : Idx n) (k : Fin 3) (x : Gas n) :
    turn i j k 0 x = x := by
  simp [turn, spin, pushPair]

private lemma curve_add {E : Type*} [Add E] (f g : ℝ → E) :
    f + g = fun t => f t + g t := by
  funext t
  simp only [Pi.add_apply]

private lemma curve_sub {E : Type*} [Sub E] (f g : ℝ → E) :
    f - g = fun t => f t - g t := by
  funext t
  simp only [Pi.sub_apply]

private lemma curve_smul {E : Type*} [SMul ℝ E] (c : ℝ) (f : ℝ → E) :
    c • f = fun t => c • f t := by
  funext t
  simp only [Pi.smul_apply]

private lemma displacement_speed (k : Fin 3) (v : V) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) • (spin k (2 * t) v - v))
      (cross (axis k) v) 0 := by
  have ht : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
  have hs : HasDerivAt (fun t : ℝ => spin k (2 * t) v)
      ((2 : ℝ) • cross (axis k) v) 0 := by
    have h :=
      ((ht.cos.smul_const v).add (ht.sin.smul_const (cross (axis k) v))).add
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ht.cos).mul_const (v k)).smul_const
          (axis k))
    simp [curve_add, curve_sub] at h
    exact h
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have h := (hs.sub_const v).const_smul (1 / 2 : ℝ)
  simp only [curve_smul, smul_smul, hhalf, one_smul] at h
  exact h

private lemma single_speed {n : ℕ} (i : Idx n) {g : ℝ → V} {v : V}
    (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t : ℝ => (Pi.single i (g t) : Gas n))
      (Pi.single i v) 0 := by
  apply hasDerivAt_pi.mpr
  intro a
  by_cases ha : a = i
  · subst a
    simpa only [Pi.single_eq_same] using hg
  · simpa [Pi.single_apply, ha, Ne.symm ha] using
      (hasDerivAt_const (0 : ℝ) (0 : V))

theorem turn_speed {n : ℕ} (i j : Idx n) (k : Fin 3) (x : Gas n) :
    HasDerivAt (fun t : ℝ => turn i j k t x) (pairDirection i j k x) 0 := by
  have hd := displacement_speed k (x i - x j)
  have h :=
    (hasDerivAt_const (0 : ℝ) x).add ((single_speed i hd).sub (single_speed j hd))
  simp only [curve_add, curve_sub, zero_add] at h
  unfold turn pairDirection pushPair
  exact h

private lemma axis_coord (k a : Fin 3) :
    axis k a = (Pi.single k (1 : ℝ) : Fin 3 → ℝ) a := by
  rfl

private lemma single_decomp {n : ℕ} (i : Idx n) (v : V) :
    (Pi.single i v : Gas n) =
      v 0 • (Pi.single i (axis 0) : Gas n) +
      v 1 • (Pi.single i (axis 1) : Gas n) +
      v 2 • (Pi.single i (axis 2) : Gas n) := by
  funext a
  by_cases ha : a = i
  · subst a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    ext b
    change v b = v 0 * axis 0 b + v 1 * axis 1 b + v 2 * axis 2 b
    fin_cases b <;> simp [axis_coord, Pi.single_apply]
  · simp [Pi.single_apply, ha, Ne.symm ha]

private lemma fderiv_single {n : ℕ} (f : Field n) (x : Gas n) (i : Idx n) (v : V) :
    fderiv ℝ f x (Pi.single i v) =
      v 0 * grad f x i 0 + v 1 * grad f x i 1 + v 2 * grad f x i 2 := by
  rw [single_decomp i v]
  simp only [map_add, map_smul, smul_eq_mul] <;> rfl

private lemma cross_axis_pairing (k : Fin 3) (v w : V) :
    cross (axis k) v 0 * w 0 + cross (axis k) v 1 * w 1 +
      cross (axis k) v 2 * w 2 = cross v w k := by
  change (axis k 1 * v 2 - axis k 2 * v 1) * w 0 +
      (axis k 2 * v 0 - axis k 0 * v 2) * w 1 +
      (axis k 0 * v 1 - axis k 1 * v 0) * w 2 =
    ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2,
      v 0 * w 1 - v 1 * w 0] k
  fin_cases k <;> simp [axis_coord, Pi.single_apply] <;> ring

theorem rotation_speed {n : ℕ} (i j : Idx n) (k : Fin 3) (x : Gas n) (f : Field n) :
    fderiv ℝ f x (pairDirection i j k x) = rotation f i j x k := by
  unfold pairDirection pushPair rotation
  rw [map_sub, fderiv_single, fderiv_single]
  refine Eq.trans ?_ (cross_axis_pairing k (x i - x j) (grad f x i - grad f x j))
  have hsub (v w : V) (a : Fin 3) : (v - w) a = v a - w a := rfl
  simp only [hsub]
  ring

end Landau
