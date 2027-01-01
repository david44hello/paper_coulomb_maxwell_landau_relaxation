-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem raw_weight_meas {n : ℕ} (g : Idx n → V → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (t : Finset (Idx n)) :
    Measurable (fun x : Gas n => ∏ j ∈ t, g j (x j)) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact measurable_const
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    have he : Measurable (fun x : Gas n => x i) :=
      measurable_pi_apply i
    exact ((hg i).comp he).mul ih

private theorem raw_rect {n : ℕ} (μ : Idx n → Measure V)
    [∀ i, SigmaFinite (μ i)] (g : Idx n → V → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (t : Finset (Idx n))
    (s : Idx n → Set V) (hs : ∀ i, MeasurableSet (s i)) :
    (∫⁻ x in Set.pi Set.univ s, ∏ j ∈ t, g j (x j) ∂Measure.pi μ) =
      ∏ j, (if j ∈ t then (μ j).withDensity (g j) else μ j) (s j) := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    simp [Measure.pi_pi]
  | @insert i t hi ih =>
    let w : Gas n → ℝ≥0∞ := fun x => ∏ j ∈ t, g j (x j)
    let ρ : Idx n → Measure V :=
      fun j => if j ∈ t then (μ j).withDensity (g j) else μ j
    let c : ℝ≥0∞ := ∏ j ∈ Finset.univ.erase i, ρ j (s j)
    let ν : Measure (Gas n) :=
      ((Measure.pi μ).restrict (Set.pi Set.univ s)).withDensity w
    have hw : Measurable w := raw_weight_meas g hg t
    have he : Measurable (fun x : Gas n => x i) :=
      measurable_pi_apply i
    have hsplit (a : Idx n → ℝ≥0∞) :
        (∏ j, a j) = (∏ j ∈ Finset.univ.erase i, a j) * a i := by
      rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hmap : ν.map (fun x : Gas n => x i) =
        c • (μ i).restrict (s i) := by
      apply Measure.ext
      intro u hu
      let r : Idx n → Set V := fun j => if j = i then u ∩ s i else s j
      have hr : ∀ j, MeasurableSet (r j) := by
        intro j
        dsimp only [r]
        split
        · exact hu.inter (hs i)
        · exact hs j
      have hrect : (fun x : Gas n => x i) ⁻¹' u ∩ Set.pi Set.univ s =
          Set.pi Set.univ r := by
        apply Set.ext
        intro x
        constructor
        · rintro ⟨hxu, hxs⟩ j _
          by_cases hj : j = i
          · subst j
            have hxi : x i ∈ u ∩ s i :=
              ⟨hxu, hxs i (Set.mem_univ _)⟩
            simpa only [r, if_pos rfl] using hxi
          · simpa only [r, if_neg hj] using hxs j (Set.mem_univ _)
        · intro hx
          have hxi : x i ∈ u ∩ s i := by
            simpa only [r, if_pos rfl] using hx i (Set.mem_univ _)
          refine ⟨hxi.1, ?_⟩
          intro j _
          by_cases hj : j = i
          · subst j
            exact hxi.2
          · simpa only [r, if_neg hj] using hx j (Set.mem_univ _)
      rw [Measure.map_apply he hu, Measure.smul_apply,
        Measure.restrict_apply hu]
      unfold ν
      rw [withDensity_apply _ (he hu), Measure.restrict_restrict (he hu),
        hrect]
      unfold w
      rw [ih r hr]
      change (∏ j, ρ j (r j)) = c * μ i (u ∩ s i)
      rw [hsplit]
      refine congrArg₂ (fun a b : ℝ≥0∞ => a * b) ?_ ?_
      · unfold c
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [r, if_neg hji]
      · simp [ρ, hi, r]
    calc
      _ = ∫⁻ x, g i (x i) ∂ν := by
        unfold ν
        rw [lintegral_withDensity_eq_lintegral_mul]
        · refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Finset.prod_insert hi, w, Pi.mul_apply, mul_comm]
        · exact hw
        · exact (hg i).comp he
      _ = ∫⁻ v, g i v ∂(ν.map (fun x : Gas n => x i)) := by
        rw [lintegral_map (hg i) he]
      _ = c * ((μ i).withDensity (g i)) (s i) := by
        rw [hmap, lintegral_smul_measure, withDensity_apply _ (hs i)]
        <;> rfl
      _ = _ := by
        rw [hsplit]
        refine congrArg₂ (fun a b : ℝ≥0∞ => a * b) ?_ ?_
        · unfold c
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [ρ, Finset.mem_insert, hji, false_or]
        · simp

theorem pair_integral {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (ρ : V → ℝ≥0∞) (hm : Measurable ρ) (hp : ∫⁻ v, ρ v = 1)
    (a : V × V → ℝ≥0∞) (ha : Measurable a) :
    (∫⁻ x, a (x i,x j) * ∏ k ∈ (Finset.univ.erase i).erase j, ρ (x k) ∂flatVol n) =
      ∫⁻ z, a z ∂(volume.prod volume) := by
  let P := fun x : Gas n => (x i,x j)
  let t := (Finset.univ.erase i).erase j
  let w := fun x : Gas n => ∏ k ∈ t, ρ (x k)
  have hP : Measurable P := by unfold P; fun_prop
  have hw : Measurable w := raw_weight_meas (fun _ => ρ) (fun _ => hm) t
  have hmap : volume.prod volume = ((flatVol n).withDensity w).map P := by
    apply Measure.prod_eq
    intro U W hU hW
    let s := fun k : Idx n => if k = i then U else if k = j then W else univ
    have hs : ∀ k, MeasurableSet (s k) := by
      intro k
      unfold s
      split
      · exact hU
      split
      · exact hW
      exact MeasurableSet.univ
    have he : P ⁻¹' (U ×ˢ W) = Set.pi Set.univ s := by
      ext x
      constructor
      · rintro ⟨hi,hj⟩ k _
        change x i ∈ U at hi
        change x j ∈ W at hj
        by_cases h : k = i
        · simpa [s,h]
        by_cases h' : k = j
        · simpa [s,h',Ne.symm hij]
        simp [s,h,h']
      · intro h
        change x i ∈ U ∧ x j ∈ W
        exact ⟨by simpa [s] using h i (Set.mem_univ _),
          by simpa [s,Ne.symm hij] using h j (Set.mem_univ _)⟩
    rw [Measure.map_apply hP (hU.prod hW),withDensity_apply _ (hP (hU.prod hW)),he]
    unfold w flatVol
    rw [raw_rect _ (fun _ => ρ) (fun _ => hm) t s hs]
    let F := fun k => (if k ∈ t then (volume : Measure V).withDensity ρ else volume) (s k)
    change (∏ k, F k) = _
    have hi : F i = volume U := by simp [F,s,t]
    have hj : F j = volume W := by simp [F,s,t,Ne.symm hij]
    have ho : ∏ k ∈ t, F k = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hx := (Finset.mem_erase.mp hk)
      have hy := Finset.mem_erase.mp hx.2
      simp [F,hk,s,hx.1,hy.1,withDensity_apply _ MeasurableSet.univ,hp]
    rw [← Finset.mul_prod_erase _ F (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ F (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩),hi,hj,ho,mul_one]
  rw [hmap,lintegral_map ha hP]
  change _ = ∫⁻ x, (a ∘ P) x ∂(flatVol n).withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (ha.comp hP)]
  exact lintegral_congr fun x => mul_comm _ _

end Landau
