-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.Balance
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

def conjugateFlow {n : ℕ} (e : Gas n ≃ᵐ Gas n) (S : Flow n) : Flow n :=
  fun t f => (S t (f ∘ e)) ∘ e.symm

/-- Composition with the inverse, then with the map, changes nothing. -/
private theorem conjugate_cancel {n : ℕ} (e : Gas n ≃ᵐ Gas n) (f : Field n) :
    (f ∘ e.symm) ∘ e = f := by
  funext x
  exact congrArg f (e.symm_apply_apply x)

/-- The conjugate flow at an image point. -/
private theorem conjugate_at {n : ℕ} (e : Gas n ≃ᵐ Gas n) (S : Flow n) (t : ℝ)
    (f : Field n) (x : Gas n) :
    conjugateFlow e S t f (e x) = S t (f ∘ e) x := by
  exact congrArg (S t (f ∘ e)) (e.symm_apply_apply x)

/-- The pairing of a conjugate flow, moved to the original coordinates. -/
private theorem conjugate_pairing {n : ℕ} (e : Gas n ≃ᵐ Gas n) (S : Flow n)
    (hp : MeasurePreserving e (πN n) (πN n)) (t : ℝ) (f g : Field n) :
    (∫ x, conjugateFlow e S t f x * g x ∂πN n) =
      ∫ x, S t (f ∘ e) x * (g ∘ e) x ∂πN n := by
  have h1 := hp.integral_comp' (fun y : Gas n => conjugateFlow e S t f y * g y)
  refine h1.symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show conjugateFlow e S t f (e x) * g (e x) = S t (f ∘ e) x * g (e x)
  rw [conjugate_at e S t f x]

/-- The difference quotient integral of a conjugate flow. -/
private theorem conjugate_quotient {n : ℕ} (e : Gas n ≃ᵐ Gas n) (S : Flow n)
    (hp : MeasurePreserving e (πN n) (πN n)) (t : ℝ) (f : Field n) :
    (∫ x, ((f ∘ e) x - S t (f ∘ e) x) * (f ∘ e) x ∂πN n) =
      ∫ x, (f x - conjugateFlow e S t f x) * f x ∂πN n := by
  have h1 := hp.integral_comp'
    (fun y : Gas n => (f y - conjugateFlow e S t f y) * f y)
  refine Eq.trans ?_ h1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (f (e x) - S t (f ∘ e) x) * f (e x) =
    (f (e x) - conjugateFlow e S t f (e x)) * f (e x)
  rw [conjugate_at e S t f x]

/-- The increment of a conjugate flow is the conjugate of the increment. -/
private theorem conjugate_increment {n : ℕ} (e : Gas n ≃ᵐ Gas n) (S : Flow n)
    (t : ℝ) (f : Field n) :
    (S t (f ∘ e) - f ∘ e) ∘ e.symm = conjugateFlow e S t f - f := by
  funext x
  show S t (f ∘ e) (e.symm x) - f (e (e.symm x)) = S t (f ∘ e) (e.symm x) - f x
  exact congrArg (fun y : Gas n => S t (f ∘ e) (e.symm x) - f y)
    (e.apply_symm_apply x)

theorem generated_conjugate {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n}
    (hs : Generated Q S) (e : Gas n ≃ᵐ Gas n) (hp : MeasurePreserving e (πN n) (πN n))
    (he : ∀ f : Field n, Q (f ∘ e) = Q f) :
    Generated Q (conjugateFlow e S) := by
  have hq : MeasurePreserving e.symm (πN n) (πN n) := MeasurePreserving.symm e hp
  constructor
  · -- start
    intro f
    show (S 0 (f ∘ e)) ∘ e.symm = f
    rw [hs.start (f ∘ e)]
    funext x
    exact congrArg f (e.apply_symm_apply x)
  · -- measurable
    intro t ht f hf hi
    have h1 : Measurable (S t (f ∘ e)) :=
      hs.measurable t ht (f ∘ e) (hf.comp e.measurable)
        (hp.integrable_comp_of_integrable hi)
    exact h1.comp e.symm.measurable
  · -- respects
    intro t ht f g hfg
    have h1 : f ∘ e =ᵐ[πN n] g ∘ e := hp.quasiMeasurePreserving.ae_eq_comp hfg
    have h2 := hq.quasiMeasurePreserving.ae_eq_comp (hs.respects t ht (f ∘ e) (g ∘ e) h1)
    exact h2
  · -- add
    intro t ht f g hf hg
    have h1 := hs.add t ht (f ∘ e) (g ∘ e)
      (hp.integrable_comp_of_integrable hf) (hp.integrable_comp_of_integrable hg)
    have h2 := hq.quasiMeasurePreserving.ae_eq_comp h1
    exact h2
  · -- scale
    intro t ht c f hf
    have h1 := hs.scale t ht c (f ∘ e) (hp.integrable_comp_of_integrable hf)
    have h2 := hq.quasiMeasurePreserving.ae_eq_comp h1
    exact h2
  · -- comp
    intro s t h0s h0t f hf
    have h1 := hs.comp s t h0s h0t (f ∘ e) (hp.integrable_comp_of_integrable hf)
    have h2 := hq.quasiMeasurePreserving.ae_eq_comp h1
    have h3 : conjugateFlow e S s (conjugateFlow e S t f) =
        (S s (S t (f ∘ e))) ∘ e.symm := by
      show (S s (((S t (f ∘ e)) ∘ e.symm) ∘ e)) ∘ e.symm =
        (S s (S t (f ∘ e))) ∘ e.symm
      exact congrArg (fun q : Field n => (S s q) ∘ e.symm)
        (conjugate_cancel e (S t (f ∘ e)))
    rw [h3]
    exact h2
  · -- positive
    intro t ht f hf h0
    have h1 : ∀ᵐ x ∂πN n, (0 : ℝ) ≤ f x := h0
    have h2 : ∀ᵐ x ∂πN n, (0 : ℝ) ≤ f (e x) := hp.quasiMeasurePreserving.ae h1
    have h3 : ∀ᵐ x ∂πN n, (0 : ℝ) ≤ S t (f ∘ e) x :=
      hs.positive t ht (f ∘ e) (hp.integrable_comp_of_integrable hf) h2
    have h4 : ∀ᵐ x ∂πN n, (0 : ℝ) ≤ S t (f ∘ e) (e.symm x) :=
      hq.quasiMeasurePreserving.ae h3
    exact h4
  · -- one
    intro t ht
    have h1 := hq.quasiMeasurePreserving.ae_eq_comp (hs.one t ht)
    exact h1
  · -- contraction
    intro p h1p t ht f hf
    obtain ⟨ha, hb⟩ := hs.contraction p h1p t ht (f ∘ e) (hf.comp_measurePreserving hp)
    have h2 := eLpNorm_comp_measurePreserving (p := p) ha.aestronglyMeasurable hq
    have h3 := eLpNorm_comp_measurePreserving (p := p) hf.aestronglyMeasurable hp
    have h4 : MemLp ((S t (f ∘ e)) ∘ e.symm) p (πN n) := ha.comp_measurePreserving hq
    have h5 : eLpNorm ((S t (f ∘ e)) ∘ e.symm) p (πN n) ≤ eLpNorm f p (πN n) :=
      (h2.le.trans hb).trans h3.le
    exact ⟨h4, h5⟩
  · -- selfAdjoint
    intro t ht f g hf hg
    have h1 := hs.selfAdjoint t ht (f ∘ e) (g ∘ e)
      (hf.comp_measurePreserving hp) (hg.comp_measurePreserving hp)
    have h2 := conjugate_pairing e S hp t f g
    have h3 := conjugate_pairing e S hp t g f
    have h4 : (∫ x, (f ∘ e) x * S t (g ∘ e) x ∂πN n) =
        ∫ x, S t (g ∘ e) x * (f ∘ e) x ∂πN n :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have h5 : (∫ x, conjugateFlow e S t g x * f x ∂πN n) =
        ∫ x, f x * conjugateFlow e S t g x ∂πN n :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    exact h2.trans (h1.trans (h4.trans (h3.symm.trans h5)))
  · -- strong
    intro f hf
    have hfe : MemLp (f ∘ e) 2 (πN n) := hf.comp_measurePreserving hp
    refine (hs.strong (f ∘ e) hfe).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0t : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
    have hm : MemLp (S t (f ∘ e)) 2 (πN n) :=
      (hs.contraction 2 one_le_two t h0t (f ∘ e) hfe).1
    have h2 := eLpNorm_comp_measurePreserving (p := 2)
      (hm.sub hfe).aestronglyMeasurable hq
    exact h2.symm.trans
      (congrArg (fun q : Field n => eLpNorm q 2 (πN n)) (conjugate_increment e S t f))
  · -- quadratic
    intro f hf
    have h1 := hs.quadratic (f ∘ e) (hf.comp_measurePreserving hp)
    refine (he f).symm.trans (h1.trans ?_)
    refine iSup_congr fun t => ?_
    exact congrArg (fun r : ℝ => ENNReal.ofReal (r / t.val))
      (conjugate_quotient e S hp t.val f)

end Landau
