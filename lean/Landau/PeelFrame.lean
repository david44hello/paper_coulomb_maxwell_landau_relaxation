-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

/-- A bounded representative, so restriction along a lower-dimensional
sphere can be used without choosing versions on every slice. -/
structure Boxed (f : Ω → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, f x ∈ Icc 0 B

namespace Boxed
variable {f : Ω → ℝ}

theorem integrable [IsProbabilityMeasure μ] (hf : Boxed f B) : Integrable f μ := by
  refine (integrable_const B).mono' hf.meas.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf.bound x).1]; exact (hf.bound x).2

theorem mean [IsProbabilityMeasure μ] (hf : Boxed f B) :
    (∫ x, f x ∂μ) ∈ Icc 0 B := by
  refine ⟨integral_nonneg (fun x => (hf.bound x).1), ?_⟩
  simpa using integral_mono hf.integrable (integrable_const (μ := μ) B)
    (fun x => (hf.bound x).2)

theorem precomp {X : Type*} [MeasurableSpace X] {u : X → Ω} (hf : Boxed f B)
    (hu : Measurable u) : Boxed (fun x => f (u x)) B :=
  ⟨hf.meas.comp hu, fun x => hf.bound (u x)⟩

end Boxed

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}

theorem make_frame (hs : k + 2 + A.card = n + 2) : Nonempty (Frame A k) := by
  let S := (Aᶜ : Finset (Idx n))
  have hc : Fintype.card (↥S) = k+2 := by
    have h := Finset.card_compl_add_card A
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    unfold S
    omega
  let t : ↥S ≃ Idx k := Fintype.equivFinOfCardEq hc
  let b : Idx n → Idx k := fun x => if hx : x ∈ S then t ⟨x,hx⟩ else 0
  let d : Idx k ↪ Idx n := ⟨fun x => (t.symm x).val,Subtype.val_injective.comp t.symm.injective⟩
  refine ⟨⟨d,b,fun x => Finset.mem_compl.mp (t.symm x).property,?_,?_,hs⟩⟩
  · intro x
    change b (t.symm x).val = x
    simp only [b,dite_eq_left (t.symm x).property,t.apply_symm_apply]
  · intro x hx
    have hx' : x ∈ S := Finset.mem_compl.mpr hx
    simp only [b,dite_eq_left hx']
    exact congrArg Subtype.val (t.symm_apply_apply ⟨x,hx'⟩)

def readout (A : Finset (Idx n)) (v : Gas n) : Data A := fun i => v i.val

lemma readout_meas (A : Finset (Idx n)) : Measurable (readout A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

lemma observed_nonneg (a : Data A) : 0 ≤ observed a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma observed_readout (v : Gas n) (A : Finset (Idx n)) :
    observed (readout A v) = markEnergy A v := by
  rw [observed,Finset.univ_eq_attach]
  exact Finset.sum_attach A (fun i => ‖v i‖ ^ 2)

namespace Frame
variable (r : Frame A k)

lemma fill_joint (r : Frame A k) : Measurable (fun z : Data A × Gas k => fill r z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ A
  · simp only [fill,dite_eq_left hi]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [fill,dite_eq_right hi,variance,used,observed,offset]
    fun_prop

lemma fill_meas (r : Frame A k) (a : Data A) : Measurable (fill r a) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ A
  · simp only [fill,dite_eq_left hi]
    exact measurable_const
  · simp only [fill,dite_eq_right hi]
    fun_prop

lemma avg_meas (r : Frame A k) {g : Gas n → ℝ} (hg : Measurable g) :
    Measurable (avg r g) := by
  let _ := gas_probability k
  exact ((hg.comp r.fill_joint).stronglyMeasurable.integral_prod_right' (ν := πN k)).measurable

lemma fill_at (a : Data A) (y : Gas k) (i : Idx k) :
    fill r a y (r.inc i) = offset k a + √(variance k a) • y i := by
  simp only [fill, dite_eq_right (r.outside i), r.left]

lemma read_fill (a : Data A) (y : Gas k) : readout A (fill r a y) = a := by
  funext i
  simp only [readout,fill,dite_eq_left i.property]

lemma load_fill (a : Data A) (y : Gas k) : markEnergy A (fill r a y) = observed a := by
  rw [← observed_readout,read_fill]

lemma count (r : Frame A k) : Count k + A.card = Count n := by
  unfold Count
  exact_mod_cast r.size

end Frame

/-- One-coordinate conditional densities. A history belongs to the indicated
set of coordinates. Changing the other coordinates has no effect. -/
abbrev Family (n : ℕ) := Finset (Idx n) → Idx n → (Gas n → ℝ)

structure Factor (A : Finset (Idx n)) (p : Idx n → (Gas n → ℝ)) : Prop where
  meas : ∀ i, Measurable (p i)
  nonneg : ∀ i v, 0 ≤ p i v
  bounded : ∃ M : ℝ, ∀ i v, p i v ≤ M
  localize : ∀ i v w, (∀ j ∈ A, v j = w j) → p i v = p i w
  unit : ∀ i ∈ A, ∀ v, Integrable (fun t : V => p i (Function.update v i t)) volume ∧
    (∫ t : V, p i (Function.update v i t)) ≤ 1

def score (p : Idx n → (Gas n → ℝ)) (i : Idx n) (v : Gas n) := log (max 1 (p i v))
def total (A : Finset (Idx n)) (p : Idx n → (Gas n → ℝ)) (v : Gas n) := ∑ i ∈ A, score p i v

theorem Factor.score_box {A : Finset (Idx n)} {q : Idx n → (Gas n → ℝ)} (hq : Factor A q) :
    ∃ M, ∀ i, Boxed (score q i) M := by
  obtain ⟨M,hM⟩ := hq.bounded
  refine ⟨log (max 1 M), fun i => ⟨(measurable_const.max (hq.meas i)).log, fun v => ?_⟩⟩
  have hh := le_max_left (1:ℝ) (q i v)
  exact ⟨Real.log_nonneg hh, Real.log_le_log (zero_lt_one.trans_le hh)
    (max_le_max le_rfl (hM i v))⟩

theorem Factor.total_box {A : Finset (Idx n)} {q : Idx n → (Gas n → ℝ)} (hq : Factor A q) :
    ∃ M, Boxed (total A q) M := by
  obtain ⟨M,hM⟩ := hq.score_box
  refine ⟨∑ _i ∈ A, M, Finset.measurable_fun_sum _ fun i _ => (hM i).meas, fun v =>
    ⟨Finset.sum_nonneg fun i _ => ((hM i).bound v).1, ?_⟩⟩
  exact Finset.sum_le_sum fun i _ => ((hM i).bound v).2

lemma zero_factor (A : Finset (Idx n)) : Factor A (fun _ _ => 0) :=
  ⟨fun _ => measurable_const,fun _ _ => le_rfl,⟨0,fun _ _ => le_rfl⟩,fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨integrable_zero _ _ _,by simp⟩⟩

end Peel

end Landau
